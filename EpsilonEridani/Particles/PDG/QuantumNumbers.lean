/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
meta import Mathlib.Tactic.SetNotationForOrder  -- registers subsetDotNotationLinter for scoped lint

/-!
# Quantum-number fields from the PDG particle table

The PDG SQLite table `pdgparticle` supplies spin, isospin, three parity signs, and electric
charge. `QuantumNumbers.parse` decodes these fields independently of the Monte Carlo number.
The result preserves reported uncertainty about discrete quantum numbers, including a lower
bound on spin and a pair of listed isospin labels. A blank field denotes an absent value. An
unrecognized field causes the row to fail parsing.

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
  /-- The source marks the spin with a question mark. -/
  | unknown
  deriving DecidableEq

/-- An isospin assignment in doubled units. -/
inductive Isospin where
  /-- A single reported isospin. -/
  | exact (twoI : ℕ)
  /-- Two isospin labels listed together, in source order. -/
  | pair (first second : ℕ)
  deriving DecidableEq

/-- A parity assignment reported by the database. -/
inductive Parity where
  /-- Positive parity. -/
  | pos
  /-- Negative parity. -/
  | neg
  /-- The source marks the parity with a question mark. -/
  | unknown
  deriving DecidableEq

/-- Text of the six quantum-number columns. SQLite NULL is represented by the empty string. -/
structure RawFields where
  /-- Spin (`quantum_j`). -/
  spin : String
  /-- Isospin (`quantum_i`). -/
  isospin : String
  /-- Intrinsic parity (`quantum_p`). -/
  parity : String
  /-- Charge conjugation (`quantum_c`). -/
  cParity : String
  /-- G-parity (`quantum_g`). -/
  gParity : String
  /-- Electric charge, using the text returned by SQLite's `CAST(charge AS TEXT)`. -/
  charge : String

/-- Quantum-number columns decoded independently of any particle-number assignment. -/
structure Fields where
  /-- Spin, when reported. -/
  spin : Option Spin
  /-- Isospin, when reported. -/
  isospin : Option Isospin
  /-- Intrinsic parity, when reported. -/
  parity : Option Parity
  /-- Charge conjugation, when reported. -/
  cParity : Option Parity
  /-- G-parity, when reported. -/
  gParity : Option Parity
  /-- Three times electric charge in units of the positron charge, when reported. -/
  charge3 : Option ℤ
  deriving DecidableEq

/-- Read the six columns of a PDG particle-table record. The outer `none` denotes a syntax
error. Empty columns are retained as `none` inside a successful result. Angular momenta
are written as nonnegative integers or fractions with denominator two. A spin lower bound
starts with `>=`, and paired isospin labels are separated by a comma. Whole charges use
SQLite's decimal form with suffix `.0`. The two rounded decimal spellings used for quark
charges in `pdg-2026.0.sqlite` decode to the exact charges in thirds. -/
def parse (raw : RawFields) : Option Fields := do
  let spin ← parseOptional parseSpin raw.spin.toList
  let isospin ← parseOptional parseIsospin raw.isospin.toList
  let parity ← parseOptional parseParity raw.parity.toList
  let cParity ← parseOptional parseParity raw.cParity.toList
  let gParity ← parseOptional parseParity raw.gParity.toList
  let charge3 ← parseOptional parseCharge3 raw.charge.toList
  return ⟨spin, isospin, parity, cParity, gParity, charge3⟩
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
  parseSpin (cs : List Char) : Option Spin :=
    match cs with
    | ['?'] => some .unknown
    | '>' :: '=' :: rest => (parseDoubled rest).map Spin.atLeast
    | _ => (parseDoubled cs).map Spin.exact
  /-- Decode one isospin label or two comma-separated labels. -/
  parseIsospin (cs : List Char) : Option Isospin := do
    let (i, rest) ← doubledPrefix cs
    match rest with
    | [] => some (.exact i)
    | ',' :: tail => (parseDoubled tail).map (Isospin.pair i)
    | _ => none
  /-- Decode a parity sign or an explicit unknown. -/
  parseParity : List Char → Option Parity
    | ['+'] => some .pos
    | ['-'] => some .neg
    | ['?'] => some .unknown
    | _ => none
  /-- Decode an unsigned whole charge with the SQLite suffix `.0` into thirds. -/
  parseWholeCharge3 (cs : List Char) : Option ℤ := do
    let (n, ['.', '0']) ← natPrefix cs | none
    return 3 * (n : ℤ)
  /-- Decode a signed whole charge or one of SQLite's two rounded quark-charge spellings
  into exact integer thirds. -/
  parseCharge3 (cs : List Char) : Option ℤ :=
    if cs = "-0.33333333333333332".toList then some (-1)
    else if cs = "0.66666666666666663".toList then some 2
    else
      match cs with
      | '-' :: rest => (parseWholeCharge3 rest).map Neg.neg
      | _ => parseWholeCharge3 cs
  /-- Treat an empty field as absent and propagate decoding failure for a nonempty field. -/
  parseOptional {α : Type} (decode : List Char → Option α) :
      List Char → Option (Option α)
    | [] => some none
    | c :: cs => (decode (c :: cs)).map some

end

/-- An empty set of source columns parses with all six quantum numbers absent. -/
@[simp] theorem parse_empty :
    parse ⟨"", "", "", "", "", ""⟩ = some ⟨none, none, none, none, none, none⟩ := (rfl)

-- A nonempty malformed field causes a parse failure even when all other fields are empty.
example : parse ⟨"1/3", "", "", "", "", ""⟩ = none := by decide +kernel
example : parse ⟨"", "", "", "", "", "0.33333333333333332"⟩ = none := by decide +kernel

end EpsilonEridani.Particles.PDG.QuantumNumbers
