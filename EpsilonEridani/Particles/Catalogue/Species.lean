/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Antiparticle
public import EpsilonEridani.Particles.Catalogue.Measured.Basic
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Particle species as catalogue entries

A species, as a particle table lists it, is a quantum-number record together with what was
measured about it: a mass, which is a measured quantity or is not quoted, and a width, which is a
measured quantity, a limit, or is not quoted. Both are in GeV. A width quoted only as a bound is a
`Limit` and has no central value, so the width field holds `Measured ⊕ Limit`. A species also
carries its name and the identifier its source uses for it. These two strings are documentation
and provenance: no definition in the catalogue reads them.

A species is well formed when its record is well formed in the sense of
`QuantumRecord.IsWellFormed` and, if a mass is quoted, the interval it spans at multiplier one
lies in the nonnegative rationals. Both conditions are decidable.

The antiparticle of a species has the antiparticle record of `QuantumRecord.antiparticle` and the
same mass, width, name and provenance; a table lists one entry for a particle and its
antiparticle. The map is an involution and preserves well-formedness. A species is
self-conjugate when its record is a fixed point of `QuantumRecord.antiparticle`, equivalently
when it is a fixed point of `Species.antiparticle`. Like the record condition, this is a
condition on quantum numbers only: muonium (`e⁻μ⁺`) has a fixed-point record although
antimuonium is a distinct state.

## Main definitions

* `Species`: a quantum-number record with an optional mass, an optional width, a name and a
  provenance identifier.
* `Species.IsWellFormed`: the record is well formed and the mass interval at multiplier one is
  nonnegative.
* `Species.antiparticle`: the species with the antiparticle record.
* `Species.IsSelfConjugate`: the record of the species is its own antiparticle record.

## References

* Particle Data Group, *Review of Particle Physics* (2026), Introduction, and the reviews
  "Quark model" and "Naming scheme for hadrons".
-/

public section

namespace EpsilonEridani.Particles.Catalogue

/-- A particle species as a table lists it: its quantum numbers, its mass and width in GeV where
these are quoted, its name and the identifier of its source. A width may be quoted as a limit,
which carries no central value. The name and the provenance identifier are documentation only. -/
@[ext]
structure Species where
  /-- The quantum numbers of the species. -/
  record : QuantumRecord
  /-- The mass in GeV, where quoted. -/
  mass : Option Measured
  /-- The total width in GeV, where quoted, as a measured quantity or as a limit. -/
  width : Option (Measured ⊕ Limit)
  /-- The name of the species; documentation only. -/
  name : String
  /-- The identifier the source uses for the species; provenance only. -/
  provenance : String

-- Expose the decision procedure so that importing modules can decide concrete equalities.
@[expose] section

deriving instance DecidableEq for Species

end

namespace Species

/-- A species is well formed when its quantum-number record is well formed and, if a mass is
quoted, the lower end of the mass interval at multiplier one is nonnegative. -/
def IsWellFormed (s : Species) : Prop :=
  s.record.IsWellFormed ∧ ∀ m ∈ s.mass, 0 ≤ m.lower 1

theorem isWellFormed_iff (s : Species) :
    s.IsWellFormed ↔ s.record.IsWellFormed ∧ ∀ m ∈ s.mass, 0 ≤ m.lower 1 := Iff.rfl

instance : DecidablePred IsWellFormed := fun s =>
  decidable_of_iff _ (isWellFormed_iff s).symm

/-- The record of a well-formed species is well formed. -/
theorem IsWellFormed.record {s : Species} (h : s.IsWellFormed) : s.record.IsWellFormed :=
  (s.isWellFormed_iff.mp h).1

/-- If a well-formed species quotes a mass, the lower end of its interval at multiplier one is
nonnegative. -/
theorem IsWellFormed.lower_nonneg {s : Species} (h : s.IsWellFormed) {m : Measured}
    (hm : m ∈ s.mass) : 0 ≤ m.lower 1 :=
  (s.isWellFormed_iff.mp h).2 m hm

/-- Every mass the interval of a well-formed species allows at any multiplier `k ≤ 1` (in
particular the central value, at `k = 0`) is nonnegative. -/
theorem IsWellFormed.nonneg_of_mem_realInterval {s : Species} (h : s.IsWellFormed)
    {m : Measured} (hm : m ∈ s.mass) {k : ℚ≥0} (hk : k ≤ 1) {t : ℝ}
    (ht : t ∈ m.realInterval k) : 0 ≤ t :=
  le_trans (by exact_mod_cast (h.lower_nonneg hm).trans (m.lower_antitone hk))
    ((Measured.mem_realInterval m k).mp ht).1

/-- A species is massive if it has a quoted mass and its entire mass interval at multiplier one
is strictly positive. This is the domain condition for using all spin projections of a daughter
in a two-body partial-wave calculation. The endpoint test is exposed for kernel computation. -/
@[expose] def IsMassive (s : Species) : Prop :=
  ∃ m ∈ s.mass, 0 < m.lower 1

/-- A species is massive exactly when it quotes a mass with a positive lower endpoint. -/
theorem isMassive_def (s : Species) : s.IsMassive ↔ ∃ m ∈ s.mass, 0 < m.lower 1 := Iff.rfl

/-- The endpoint test is equivalent to strict positivity throughout the quoted mass interval. -/
theorem isMassive_iff (s : Species) :
    s.IsMassive ↔ ∃ m ∈ s.mass, (m.interval 1 : Set ℚ) ⊆ Set.Ioi 0 := by
  simp only [isMassive_def, Measured.coe_interval,
    Set.Icc_subset_Ioi_iff (Measured.lower_le_upper _ _)]

instance : DecidablePred IsMassive := fun s =>
  inferInstanceAs (Decidable (∃ m ∈ s.mass, 0 < m.lower 1))

/-- The antiparticle species: the antiparticle record, with the same mass, width, name and
provenance. The body is exposed so that the antiparticle of a concrete species computes. -/
@[expose]
def antiparticle (s : Species) : Species :=
  { s with record := s.record.antiparticle }

variable (s : Species)

@[simp] theorem record_antiparticle : s.antiparticle.record = s.record.antiparticle := (rfl)
@[simp] theorem mass_antiparticle : s.antiparticle.mass = s.mass := (rfl)
@[simp] theorem width_antiparticle : s.antiparticle.width = s.width := (rfl)
@[simp] theorem name_antiparticle : s.antiparticle.name = s.name := (rfl)
@[simp] theorem provenance_antiparticle : s.antiparticle.provenance = s.provenance := (rfl)

/-- A species is massive exactly when its antiparticle is. -/
@[simp] theorem isMassive_antiparticle_iff : s.antiparticle.IsMassive ↔ s.IsMassive := by
  simp only [isMassive_def, mass_antiparticle]

/-- The antiparticle of the antiparticle is the species itself. -/
@[simp]
theorem antiparticle_antiparticle : s.antiparticle.antiparticle = s := by
  ext <;> simp

/-- Taking the antiparticle is an involution on species. -/
theorem antiparticle_involutive : Function.Involutive antiparticle :=
  antiparticle_antiparticle

theorem antiparticle_injective : Function.Injective antiparticle :=
  antiparticle_involutive.injective

@[simp]
theorem antiparticle_inj {s t : Species} : s.antiparticle = t.antiparticle ↔ s = t :=
  antiparticle_injective.eq_iff

/-- A species is well formed exactly when its antiparticle is. -/
@[simp]
theorem isWellFormed_antiparticle_iff : s.antiparticle.IsWellFormed ↔ s.IsWellFormed := by
  simp [isWellFormed_iff]

/-- The antiparticle of a well-formed species is well formed. -/
theorem IsWellFormed.antiparticle {s : Species} (h : s.IsWellFormed) :
    s.antiparticle.IsWellFormed :=
  (isWellFormed_antiparticle_iff s).mpr h

/-! ### Self-conjugate species -/

/-- A species is self-conjugate when its record is a fixed point of `QuantumRecord.antiparticle`.
This is a condition on quantum numbers only: muonium (`e⁻μ⁺`) has a fixed-point record although
antimuonium is a distinct state. -/
def IsSelfConjugate : Prop :=
  Function.IsFixedPt QuantumRecord.antiparticle s.record

theorem isSelfConjugate_iff :
    s.IsSelfConjugate ↔ Function.IsFixedPt QuantumRecord.antiparticle s.record := Iff.rfl

instance : DecidablePred IsSelfConjugate := fun s =>
  decidable_of_iff _ (isSelfConjugate_iff s).symm

/-- A species is self-conjugate exactly when its antiparticle is. -/
@[simp]
theorem isSelfConjugate_antiparticle_iff :
    s.antiparticle.IsSelfConjugate ↔ s.IsSelfConjugate := by
  rw [isSelfConjugate_iff, isSelfConjugate_iff, record_antiparticle,
    QuantumRecord.antiparticle_injective.isFixedPt_apply_iff]

/-- A species is self-conjugate exactly when it is a fixed point of `Species.antiparticle`. -/
theorem isSelfConjugate_iff_isFixedPt_antiparticle :
    s.IsSelfConjugate ↔ Function.IsFixedPt antiparticle s := by
  rw [isSelfConjugate_iff, Function.IsFixedPt, Function.IsFixedPt, Species.ext_iff]
  simp

end Species

end EpsilonEridani.Particles.Catalogue
