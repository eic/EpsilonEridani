/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Nat.Notation
meta import Mathlib.Tactic.SetNotationForOrder  -- registers subsetDotNotationLinter for scoped lint

/-!
# Quantum-number fields from the PDG particle table

The PDG SQLite table `pdgparticle` supplies spin, isospin, three parity signs, and electric
charge. `QuantumNumbers.parse` decodes these fields independently of the Monte Carlo number.
The result preserves reported uncertainty about discrete quantum numbers, including a lower
bound on spin and a pair of listed isospin labels. A blank field denotes an absent value.
An unrecognized field causes the row to fail parsing. The source can report the neutral
member's C-parity and the multiplet's G-parity on a charged member's row.

## References

* Particle Data Group, [PDG API database schema](https://pdgapi.lbl.gov/doc/schema.html),
  table `pdgparticle`.
* Particle Data Group, [2026 API release](https://pdg.lbl.gov/2026/api/index.html),
  database `pdg-2026.0.sqlite`.
-/

public section

namespace EpsilonEridani.Particles.PDG.QuantumNumbers

@[expose] section

/-- A spin assignment in doubled units. -/
inductive Spin where
  /-- A single reported spin. -/
  | exact (twoJ : ℕ)
  /-- An inclusive lower bound on the spin. -/
  | atLeast (twoJ : ℕ)
  deriving DecidableEq

/-- An isospin assignment in doubled units. -/
inductive Isospin where
  /-- A single reported isospin. -/
  | exact (twoI : ℕ)
  /-- Two isospin labels listed together, in source order. -/
  | pair (first second : ℕ)
  deriving DecidableEq

/-- The contents of a PDG field that can explicitly report an unknown value. -/
inductive Reported (α : Type*) where
  /-- The source reports a value. -/
  | value (a : α)
  /-- The source prints a question mark. -/
  | unknown
  deriving DecidableEq

/-- The single doubled spin a spin field reports. A lower bound reports none. -/
def Spin.twoJ? : Spin → Option ℕ
  | .exact twoJ => some twoJ
  | .atLeast _ => none

/-- The single doubled isospin an isospin field reports. A pair of labels reports none. -/
def Isospin.twoI? : Isospin → Option ℕ
  | .exact twoI => some twoI
  | .pair _ _ => none

/-- The value a field reports. A question mark reports none. -/
def Reported.value? {α : Type*} : Reported α → Option α
  | .value a => some a
  | .unknown => none

/-- Text of the six quantum-number columns. SQLite NULL is represented by the empty string. -/
structure RawFields where
  /-- Spin (`quantum_j`). -/
  spin : String
  /-- Isospin (`quantum_i`). -/
  isospin : String
  /-- Intrinsic parity (`quantum_p`). -/
  parity : String
  /-- Source column `quantum_c`. -/
  cColumn : String
  /-- G-parity (`quantum_g`). -/
  gParity : String
  /-- Electric charge, using the text returned by SQLite's `CAST(charge AS TEXT)`. -/
  charge : String

/-- Quantum-number columns decoded independently of any particle-number assignment.
A blank column is `none`. A question mark in spin or any of the three parity columns is
`some .unknown`. A question mark in isospin or charge causes the entire row to fail parsing. -/
structure Fields where
  /-- Spin, when reported. -/
  spin : Option (Reported Spin)
  /-- Isospin, when reported. -/
  isospin : Option Isospin
  /-- Intrinsic parity, when reported. -/
  parity : Option (Reported ℤˣ)
  /-- Decoded `quantum_c` column. On charged meson rows it can report the neutral member's
  C-parity. -/
  cColumn : Option (Reported ℤˣ)
  /-- G-parity as reported for the multiplet, including on rows for charged members. -/
  gParity : Option (Reported ℤˣ)
  /-- Three times electric charge in units of the positron charge, when reported. -/
  charge3 : Option ℤ
  deriving DecidableEq

/-- The provenance identifier and quantum-number columns of a `pdgparticle` extract row.
The Monte Carlo number is stored separately as the table key. -/
structure Entry where
  /-- PDG provenance identifier. -/
  pdgid : String
  /-- Source spellings of the quantum-number columns. -/
  raw : RawFields
  /-- The decoded quantum numbers. -/
  fields : Fields

/-- Read the six columns of a PDG particle-table record. The outer `none` denotes a syntax
error. Empty columns are retained as `none` inside a successful result. Angular momenta
are written as nonnegative integers or fractions with denominator two. A spin lower bound
starts with `>=`, and paired isospin labels are separated by a comma. Charge accepts the
SQLite spellings `n.0`, `0.33333333333333332`, and `0.66666666666666663`, each with an optional
leading minus. The result gives charge in integer thirds of the positron charge. -/
def parse (raw : RawFields) : Option Fields := do
  let spin ← parseOptional parseSpin raw.spin.toList
  let isospin ← parseOptional parseIsospin raw.isospin.toList
  let parity ← parseOptional parseParity raw.parity.toList
  let cColumn ← parseOptional parseParity raw.cColumn.toList
  let gParity ← parseOptional parseParity raw.gParity.toList
  let charge3 ← parseOptional parseCharge3 raw.charge.toList
  return ⟨spin, isospin, parity, cColumn, gParity, charge3⟩
where
  /-- Read a nonempty prefix of ASCII digits, returning its value and the remaining characters. -/
  natPrefix (cs : List Char) : Option (ℕ × List Char) :=
    match cs with
    | [] => none
    | c :: rest => if c.isDigit then some (scanDigits (c.toNat - '0'.toNat) rest) else none
  /-- Accumulate further ASCII digits into `n` until the first nondigit. -/
  scanDigits (n : ℕ) : List Char → ℕ × List Char
    | [] => (n, [])
    | c :: cs =>
      if c.isDigit then scanDigits (10 * n + (c.toNat - '0'.toNat)) cs else (n, c :: cs)
  /-- Read an integer or half-integer as twice its value, retaining the suffix. -/
  doubledPrefix (cs : List Char) : Option (ℕ × List Char) := do
    let (n, rest) ← natPrefix cs
    match rest with
    | '/' :: '2' :: tail => some (n, tail)
    | _ => some (2 * n, rest)
  /-- Decode a complete angular-momentum label in doubled units. -/
  parseDoubled (cs : List Char) : Option ℕ := do
    let (n, []) ← doubledPrefix cs | none
    return n
  /-- Decode an exact spin, a lower bound, or an explicit unknown. -/
  parseSpin (cs : List Char) : Option (Reported Spin) :=
    match cs with
    | ['?'] => some .unknown
    | '>' :: '=' :: rest => (parseDoubled rest).map fun n => .value (.atLeast n)
    | _ => (parseDoubled cs).map fun n => .value (.exact n)
  /-- Decode one isospin label or two comma-separated labels. -/
  parseIsospin (cs : List Char) : Option Isospin := do
    let (i, rest) ← doubledPrefix cs
    match rest with
    | [] => some (.exact i)
    | ',' :: tail => (parseDoubled tail).map (Isospin.pair i)
    | _ => none
  /-- Decode a parity sign or an explicit unknown. -/
  parseParity : List Char → Option (Reported ℤˣ)
    | ['+'] => some (.value 1)
    | ['-'] => some (.value (-1))
    | ['?'] => some .unknown
    | _ => none
  /-- Decode a nonnegative SQLite charge into integer thirds. -/
  parseUnsignedCharge3 (cs : List Char) : Option ℤ :=
    if cs = "0.33333333333333332".toList then some 1
    else if cs = "0.66666666666666663".toList then some 2
    else do
      let (n, ['.', '0']) ← natPrefix cs | none
      return 3 * (n : ℤ)
  /-- Decode a SQLite charge with an optional leading minus. -/
  parseCharge3 : List Char → Option ℤ
    | '-' :: rest => (parseUnsignedCharge3 rest).map Neg.neg
    | cs => parseUnsignedCharge3 cs
  /-- Treat an empty field as absent and propagate decoding failure for a nonempty field. -/
  parseOptional {α : Type} (decode : List Char → Option α) :
      List Char → Option (Option α)
    | [] => some none
    | c :: cs => (decode (c :: cs)).map some

end

@[simp] theorem Spin.twoJ?_exact (j : ℕ) : (Spin.exact j).twoJ? = some j := (rfl)

@[simp] theorem Spin.twoJ?_atLeast (j : ℕ) : (Spin.atLeast j).twoJ? = none := (rfl)

@[simp] theorem Isospin.twoI?_exact (i : ℕ) : (Isospin.exact i).twoI? = some i := (rfl)

@[simp] theorem Isospin.twoI?_pair (i i' : ℕ) : (Isospin.pair i i').twoI? = none := (rfl)

@[simp] theorem Reported.value?_value {α : Type*} (a : α) :
    (Reported.value a).value? = some a := (rfl)

@[simp] theorem Reported.value?_unknown {α : Type*} :
    (Reported.unknown : Reported α).value? = none := (rfl)

@[simp] theorem Spin.twoJ?_eq_some_iff {s : Spin} {j : ℕ} : s.twoJ? = some j ↔ s = .exact j := by
  cases s <;> simp [Spin.twoJ?]

@[simp] theorem Isospin.twoI?_eq_some_iff {t : Isospin} {i : ℕ} :
    t.twoI? = some i ↔ t = .exact i := by
  cases t <;> simp [Isospin.twoI?]

@[simp] theorem Reported.value?_eq_some_iff {α : Type*} {r : Reported α} {a : α} :
    r.value? = some a ↔ r = .value a := by
  cases r <;> simp [Reported.value?]

private theorem parseOptional_eq_none_iff {α : Type} {decode : List Char → Option α}
    {s : String} {a : Option α} (h : parse.parseOptional decode s.toList = some a) :
    a = none ↔ s = "" := by
  rw [← String.toList_eq_nil_iff]
  cases hs : s.toList with
  | nil => simpa [parse.parseOptional, hs] using h.symm
  | cons c cs =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [parse.parseOptional, hs] using h)
    simp

/-- In a successful parse, each decoded field is absent exactly when its source column is blank. -/
theorem parse_fields_eq_none_iff {raw : RawFields} {f : Fields} (h : parse raw = some f) :
    (f.spin = none ↔ raw.spin = "") ∧
    (f.isospin = none ↔ raw.isospin = "") ∧
    (f.parity = none ↔ raw.parity = "") ∧
    (f.cColumn = none ↔ raw.cColumn = "") ∧
    (f.gParity = none ↔ raw.gParity = "") ∧
    (f.charge3 = none ↔ raw.charge = "") := by
  simp only [parse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, hs, _, hi, _, hp, _, hc, _, hg, _, hq, rfl⟩ := h
  exact ⟨parseOptional_eq_none_iff hs, parseOptional_eq_none_iff hi, parseOptional_eq_none_iff hp,
    parseOptional_eq_none_iff hc, parseOptional_eq_none_iff hg, parseOptional_eq_none_iff hq⟩

/-- An empty set of source columns parses with all six quantum numbers absent. -/
@[simp] theorem parse_empty :
    parse ⟨"", "", "", "", "", ""⟩ = some ⟨none, none, none, none, none, none⟩ := rfl

-- A nonempty malformed field causes a parse failure even when all other fields are empty.
example : parse ⟨"1/3", "", "", "", "", ""⟩ = none := by decide +kernel

end EpsilonEridani.Particles.PDG.QuantumNumbers
