import Lean

/-!
# `DeclGraph`: declaration-level dependency graph of a Lean library

Reads the compiled environment (like `scripts/Axioms.lean`) and writes one JSON object per line:

* `{"k":"decl", name, mod, kind, auto, type:[..], value:[..]}` for every declaration defined in a
  project module. `type` lists the constants its statement mentions, `value` the constants that
  occur only in its body/proof. `auto` marks compiler-generated declarations.
* `{"k":"ext", name, mod, kind}` for every upstream constant referenced by the above (the
  one-hop frontier into Mathlib/Physlib/...).
* `{"k":"inst", name, mod, cls, heads:[..], prem:[..]}` for every instance in the environment
  (project and upstream). `heads` is the head constant of each argument of the class application
  (`"_"` for a bound variable, `"?"` otherwise); `prem` the classes of the instance-implicit
  hypotheses. Instances whose heads are all `"_"` and that have one premise are class
  implications (`Field α → Ring α`).

Usage, after `lake build` (raise `vm.max_map_count` first, as the workflows do):

  lake env lean --run scripts/DeclGraph.lean decl-graph.jsonl EpsilonEridani

Optional further arguments name the modules to import; by default every `.lean` file under the
directory named like the root prefix is imported.
-/

open Lean

/-- Build the environment from the given imported modules and run `act` in `CoreM`
(same pattern as `scripts/Axioms.lean`). -/
def withImportedEnv {α} (modules : Array Name) (act : CoreM α) : IO α := do
  initSearchPath (← findSysroot)
  -- `loadExts := true`: the instance, class, structure and matcher tables live in environment
  -- extensions, which `Lean.withImportModules` leaves unloaded. The process exits right after,
  -- so the memory-mapped regions are never freed while in use.
  unsafe Lean.enableInitializersExecution
  let env ← unsafe Lean.importModules (loadExts := true)
    (modules.map (fun m => { module := m })) {} (trustLevel := 1024)
  Prod.fst <$> Core.CoreM.toIO act
    (ctx := { fileName := "<declgraph>", fileMap := default, maxHeartbeats := 0 })
    (s := { env := env })

def pathToModule (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl (fun n s => Name.mkStr n s) Name.anonymous

partial def collectLeanModules (dir : System.FilePath) : IO (Array Name) := do
  let mut acc := #[]
  for entry in (← dir.readDir) do
    if (← entry.path.isDir) then
      acc := acc ++ (← collectLeanModules entry.path)
    else if entry.path.extension == some "lean" then
      acc := acc.push (pathToModule entry.path)
  return acc

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _    => "theorem"
  | .defnInfo _   => if Meta.isInstanceCore env n then "instance" else "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _  => "axiom"
  | .inductInfo _ =>
      if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"
  | .quotInfo _   => "quot"

/-- Compiler-generated declarations, to be contracted away by the analysis. -/
def isAuto (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || isRecCore env n
    || Meta.isMatcherCore env n

def names (s : NameSet) : Json :=
  Json.arr (s.foldl (init := #[]) fun acc n => acc.push (Json.str n.toString))

/-- Strip the binders of an instance type: the classes of its instance-implicit hypotheses and
the conclusion. Purely syntactic, so it needs no `MetaM`. -/
partial def instShape (e : Expr) (prem : Array Name := #[]) : Array Name × Expr :=
  match e with
  | .forallE _ d b bi =>
      let prem := if bi.isInstImplicit then
          match d.getForallBody.getAppFn with
          | .const c _ => prem.push c
          | _ => prem
        else prem
      instShape b prem
  | .mdata _ e => instShape e prem
  | e => (prem, e)

/-- What a declaration returns: a `"type"`, a `"prop"`, or a `"term"`. -/
partial def resultOf : Expr → String
  | .forallE _ _ b _ | .letE _ _ _ b _ => resultOf b
  | .mdata _ e => resultOf e
  | .sort .zero => "prop"
  | .sort _ => "type"
  | _ => "term"

def headOf (e : Expr) : String :=
  match e.getAppFn with
  | .const c _ => c.toString
  | .bvar _ => "_"
  | .sort _ => "_"
  | _ => "?"

def extract (out : System.FilePath) (roots : Array Name) : CoreM (Nat × Nat) := do
  let env ← getEnv
  let modNames := env.allImportedModuleNames
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).bind fun i => modNames[i.toNat]?
  let inProject (n : Name) : Bool :=
    match modOf n with
    | some m => roots.any fun r => r == m || r.isPrefixOf m
    | none => false
  let h ← IO.FS.Handle.mk out .write
  let mut frontier : NameSet := {}
  let mut nDecl := 0
  let mut nInst := 0
  -- `fold` over the imported constants; collect first, then write (IO inside the loop below).
  let all : Array (Name × ConstantInfo) :=
    env.constants.fold (init := #[]) fun acc n ci => acc.push (n, ci)
  for (n, ci) in all do
    let kind := kindOf env n ci
    if Meta.isInstanceCore env n then
      let (prem, concl) := instShape ci.type
      if let .const cls _ := concl.getAppFn then
        let heads := concl.getAppArgs.map fun a => Json.str (headOf a)
        for a in concl.getAppArgs do
          if let .const c _ := a.getAppFn then
            unless inProject c do frontier := frontier.insert c
        unless inProject cls do frontier := frontier.insert cls
        h.putStrLn <| Json.compress <| Json.mkObj [
          ("k", "inst"), ("name", n.toString),
          ("mod", (modOf n).map (·.toString) |>.getD ""),
          ("cls", cls.toString), ("heads", Json.arr heads),
          ("prem", Json.arr (prem.map fun c => Json.str c.toString))]
        nInst := nInst + 1
    if inProject n then
      let mut ty := ci.type.getUsedConstantsAsSet
      if let .inductInfo v := ci then
        for c in v.ctors do
          if let some cc := env.find? c then
            ty := cc.type.getUsedConstantsAsSet.foldl (init := ty) fun s x => s.insert x
      ty := ty.erase n
      let val : NameSet := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstantsAsSet.foldl (init := {}) fun s x =>
            if ty.contains x || x == n then s else s.insert x
        | none => {}
      for x in ty do
        unless inProject x do frontier := frontier.insert x
      for x in val do
        unless inProject x do frontier := frontier.insert x
      h.putStrLn <| Json.compress <| Json.mkObj [
        ("k", "decl"), ("name", n.toString),
        ("mod", (modOf n).map (·.toString) |>.getD ""),
        ("kind", kind), ("auto", isAuto env n),
        ("res", resultOf ci.type), ("proj", (env.getProjectionFnInfo? n).isSome),
        ("type", names ty), ("value", names val)]
      nDecl := nDecl + 1
  for n in frontier do
    if let some ci := env.find? n then
      h.putStrLn <| Json.compress <| Json.mkObj [
        ("k", "ext"), ("name", n.toString),
        ("mod", (modOf n).map (·.toString) |>.getD ""),
        ("kind", kindOf env n ci)]
  h.flush
  return (nDecl, nInst)

def main (args : List String) : IO UInt32 := do
  match args with
  | out :: root :: rest =>
    let rootName := root.toName
    let modules ← if rest.isEmpty then collectLeanModules (root : System.FilePath)
      else pure (rest.map String.toName).toArray
    let (nDecl, nInst) ← withImportedEnv modules (extract out #[rootName])
    if nDecl == 0 then
      IO.eprintln s!"declgraph: found 0 declarations under {root}: wrong root or nothing built."
      return 1
    IO.println s!"declgraph: {nDecl} {root} declarations, {nInst} instances -> {out}"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run DeclGraph.lean <out.jsonl> <RootPrefix> [Module ...]"
    return 1
