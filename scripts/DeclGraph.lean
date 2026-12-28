import Lean

/-!
# `DeclGraph`: declaration-level dependency graph of a Lean library

Reads the compiled environment (like `scripts/Axioms.lean`) and writes one JSON object per line for
every declaration defined in a module under the root prefix:

  {"name", "mod", "kind", "auto", "private", "res", "proj", "type":[..], "value":[..],
   "assumes":[..], "concludes":[..]}

* `kind`: `theorem`, `def`, `instance`, `structure`, `class`, `inductive`, `ctor`, `rec`, `opaque`,
  `axiom` or `quot`.
* `auto`: whether the compiler generated the declaration.
* `private`: whether it is a hand-written private declaration. These have `auto` set too, since
  their names are internal to Lean.
* `res`: what it returns once its binders are stripped: a `"type"`, a `"prop"` or a `"term"`.
* `proj`: whether it is a structure projection.
* `type`: the constants its statement mentions, including, for an inductive type, those in the types
  of its constructors.
* `value`: the constants that occur only in its body or proof.

* `assumes`: the head constants of the statement's hypotheses and arguments.
* `concludes`: the constants in what the statement says once its binders are stripped.

These may name upstream constants. Each of those gets a shorter line, `{"name", "mod", "upstream"}`,
which says where it is declared.

Usage, after `lake build` (raise `vm.max_map_count` first, as the workflows do), with the modules to
import, one per line, from `scripts/source-modules.sh`:

  mapfile -t modules < modules.txt
  lake env lean --run scripts/DeclGraph.lean decl-graph.jsonl EpsilonEridani "${modules[@]}"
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

/-- What a declaration returns: a `"type"`, a `"prop"`, or a `"term"`. -/
partial def resultOf : Expr → String
  | .forallE _ _ b _ | .letE _ _ _ b _ => resultOf b
  | .mdata _ e => resultOf e
  | .sort .zero => "prop"
  | .sort _ => "type"
  | _ => "term"

/-- The head constants of the binders' types, and the constants of what is left without binders. -/
partial def shape (e : Expr) (assumes : NameSet := {}) : NameSet × NameSet :=
  match e with
  | .forallE _ d b _ =>
      shape b (if let .const c _ := d.getForallBody.getAppFn then assumes.insert c else assumes)
  | .letE _ _ _ b _ => shape b assumes
  | .mdata _ e => shape e assumes
  | e => (assumes, e.getUsedConstantsAsSet)

def extract (out : System.FilePath) (root : Name) : CoreM Nat := do
  let env ← getEnv
  let modNames := env.allImportedModuleNames
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).bind fun i => modNames[i.toNat]?
  let inProject (n : Name) : Bool :=
    match modOf n with
    | some m => root.isPrefixOf m
    | none => false
  let h ← IO.FS.Handle.mk out .write
  let mut nDecl := 0
  let mut upstream : NameSet := {}
  -- `fold` over the imported constants; collect first, then write (IO inside the loop below).
  let all : Array (Name × ConstantInfo) :=
    env.constants.fold (init := #[]) fun acc n ci => acc.push (n, ci)
  for (n, ci) in all do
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
      for x in ty.toList ++ val.toList do
        unless inProject x do upstream := upstream.insert x
      let (assumes, concludes) := shape ci.type
      h.putStrLn <| Json.compress <| Json.mkObj [
        ("name", n.toString),
        ("mod", (modOf n).map (·.toString) |>.getD ""),
        ("kind", kindOf env n ci), ("auto", isAuto env n),
        ("private", isPrivateName n && !isAuto env (privateToUserName n)),
        ("res", resultOf ci.type), ("proj", (env.getProjectionFnInfo? n).isSome),
        ("type", names ty), ("value", names val),
        ("assumes", names assumes), ("concludes", names concludes)]
      nDecl := nDecl + 1
  for n in upstream.toList do
    h.putStrLn <| Json.compress <| Json.mkObj [
      ("name", n.toString), ("mod", (modOf n).map (·.toString) |>.getD ""), ("upstream", true)]
  h.flush
  return nDecl

def main (args : List String) : IO UInt32 := do
  match args with
  | out :: root :: modules@(_ :: _) =>
    let nDecl ← withImportedEnv (modules.map String.toName).toArray (extract out root.toName)
    if nDecl == 0 then
      IO.eprintln s!"declgraph: found 0 declarations under {root}: wrong root or nothing built."
      return 1
    IO.println s!"declgraph: {nDecl} {root} declarations -> {out}"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run DeclGraph.lean <out.jsonl> <RootPrefix> <Module> ..."
    return 1
