/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Antiparticle
public import EpsilonEridani.QFT.Quarkonium.NRQCD.QuantumNumbers
public import Mathlib.Data.Option.NAry

/-!
# The `J^{PC}` of a particle quantum-number record

`QuantumRecord.toQuantumNumbers` projects an integer-spin record with both parity eigenvalues
onto the existing quarkonium `QuantumNumbers` type. The projection recovers exactly the doubled
spin, parity and charge-conjugation eigenvalue of any record in its domain.

`QuantumRecord.HasUnattainableJPC` uses `QuantumNumbers.QqbarAttainable` to identify records
whose recorded assignment is impossible for a quark-antiquark pair. The predicate requires a
projected assignment, so records with missing eigenvalues do not qualify.
-/

public section

namespace EpsilonEridani.Particles.Catalogue.QuantumRecord

open QFT.Quarkonium

/-- Project to an integer-spin `J^{PC}` assignment when both parity eigenvalues are recorded. -/
@[expose]
def toQuantumNumbers (q : QuantumRecord) : Option QuantumNumbers :=
  if Even q.twoJ then
    Option.map₂ (fun p c => ⟨q.twoJ / 2, p, c⟩) q.parity q.cParity
  else none

/-- The projection is defined exactly on integer-spin records with both eigenvalues present. -/
@[simp]
theorem isSome_toQuantumNumbers_iff (q : QuantumRecord) :
    q.toQuantumNumbers.isSome ↔ Even q.twoJ ∧ q.parity.isSome ∧ q.cParity.isSome := by
  by_cases h : Even q.twoJ <;>
    simp [toQuantumNumbers, h, Option.isSome_iff_ne_none, not_or]

/-- The projection fails for half-integer spin or when either parity eigenvalue is missing. -/
@[simp]
theorem toQuantumNumbers_eq_none_iff (q : QuantumRecord) :
    q.toQuantumNumbers = none ↔ ¬ Even q.twoJ ∨ q.parity = none ∨ q.cParity = none := by
  rw [← Option.not_isSome_iff_eq_none, isSome_toQuantumNumbers_iff]
  simp only [not_and_or, Option.not_isSome_iff_eq_none]

/-- A projected assignment determines the doubled spin and the two recorded eigenvalues, and
those fields suffice to recover the assignment. -/
@[simp]
theorem toQuantumNumbers_eq_some_iff {q : QuantumRecord} {a : QuantumNumbers} :
    q.toQuantumNumbers = some a ↔
      q.twoJ = 2 * a.J ∧ q.parity = some a.P ∧ q.cParity = some a.C := by
  rw [toQuantumNumbers, Option.ite_none_right_eq_some, Option.map₂_eq_some_iff]
  simp only [QuantumNumbers.ext_iff, Option.mem_def, Nat.even_iff]
  constructor
  · rintro ⟨he, p, c, hp, hc, hJ, rfl, rfl⟩
    exact ⟨by omega, hp, hc⟩
  · rintro ⟨hJ, hp, hc⟩
    exact ⟨by omega, a.P, a.C, hp, hc, by omega, rfl, rfl⟩

/-- On the domain of the projection, equal outputs are equivalent to agreement on exactly the
three fields that the projection reads. -/
theorem toQuantumNumbers_eq_iff {q r : QuantumRecord} (hq : q.toQuantumNumbers.isSome) :
    q.toQuantumNumbers = r.toQuantumNumbers ↔
      q.twoJ = r.twoJ ∧ q.parity = r.parity ∧ q.cParity = r.cParity := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨hJ, hP, hC⟩ := toQuantumNumbers_eq_some_iff.mp ha
  rw [ha, eq_comm (a := some a), toQuantumNumbers_eq_some_iff, ← hJ, ← hP, ← hC]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

/-- A record and its antiparticle have the same `J^{PC}` projection. -/
@[simp]
theorem toQuantumNumbers_antiparticle (q : QuantumRecord) :
    q.antiparticle.toQuantumNumbers = q.toQuantumNumbers := by
  by_cases h : Even q.twoJ
  · unfold toQuantumNumbers
    rw [twoJ_antiparticle, parity_antiparticle_of_even h, cParity_antiparticle]
  · simp [toQuantumNumbers, h]

/-- The record has a `J^{PC}` assignment that no quark-antiquark pair can attain. -/
def HasUnattainableJPC (q : QuantumRecord) : Prop :=
  ∃ a ∈ q.toQuantumNumbers, ¬ a.QqbarAttainable

/-- A record has an unattainable assignment precisely when its projection returns a value
satisfying the complement of `QuantumNumbers.QqbarAttainable`. -/
theorem hasUnattainableJPC_def (q : QuantumRecord) :
    q.HasUnattainableJPC ↔ ∃ a ∈ q.toQuantumNumbers, ¬ a.QqbarAttainable := Iff.rfl

/-- Decide unattainability by testing the single assignment returned by the projection. -/
instance : DecidablePred HasUnattainableJPC := fun q =>
  decidable_of_iff' _ (hasUnattainableJPC_def q)

/-- Once the projection is known, the record inherits the quark-antiquark test on that value. -/
theorem hasUnattainableJPC_iff_of_eq_some {q : QuantumRecord} {a : QuantumNumbers}
    (h : q.toQuantumNumbers = some a) : q.HasUnattainableJPC ↔ ¬ a.QqbarAttainable := by
  simp [hasUnattainableJPC_def, h]

/-- A record has an unattainable `J^{PC}` assignment exactly when its antiparticle does. -/
@[simp]
theorem hasUnattainableJPC_antiparticle_iff (q : QuantumRecord) :
    q.antiparticle.HasUnattainableJPC ↔ q.HasUnattainableJPC := by
  simp only [hasUnattainableJPC_def, toQuantumNumbers_antiparticle]

/-! ### Examples -/

-- An isovector assignment with `J^{PC} = 1^{-+}`.
private def exoticRecord : QuantumRecord where
  charge3 := 0
  baryon3 := 0
  lepton := 0
  strangeness := 0
  charm := 0
  bottomness := 0
  topness := 0
  twoJ := 2
  parity := some (-1)
  cParity := some 1
  gParity := some (-1)
  twoI := some 2

example : exoticRecord.HasUnattainableJPC :=
  (hasUnattainableJPC_iff_of_eq_some (a := ⟨1, -1, 1⟩) (by decide +kernel)).mpr
    QuantumNumbers.not_qqbarAttainable_one_neg_one_one

-- Missing C-parity and half-integer spin each leave the record without a projection.
example : ({ exoticRecord with cParity := none }).toQuantumNumbers = none ∧
    ({ exoticRecord with twoJ := 3 }).toQuantumNumbers = none := by
  decide +kernel

-- The spin-zero assignment with both eigenvalues present, `0^{-+}`, is attainable.
example : ¬ ({ exoticRecord with twoJ := 0 }).HasUnattainableJPC := by
  decide +kernel

end EpsilonEridani.Particles.Catalogue.QuantumRecord
