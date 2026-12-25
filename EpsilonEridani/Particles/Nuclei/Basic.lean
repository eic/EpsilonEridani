/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Nuclei as explicit data

A nucleus, for the purposes of nuclear parton densities and nuclear geometry, is the pair of its
mass number `A` and proton number `Z ≤ A`; the neutron number `N = A - Z` is derived. The nucleus is
a value passed to every definition that depends on it, never a typeclass, so that the mass-number
dependence of a statement is always a variable.

The free proton (`A = Z = 1`) and the free neutron (`A = 1`, `Z = 0`) are nuclei too, so that a
statement about a general nucleus has the free nucleon as an instance rather than as a separate
development.

## Main definitions

* `EpsilonEridani.Particles.Nuclei.Nucleus`: a mass number `0 < A` together with a proton
  number `Z ≤ A`.
* `EpsilonEridani.Particles.Nuclei.Nucleus.neutronNumber`: the neutron number `N = A - Z`.
* `EpsilonEridani.Particles.Nuclei.Nucleus.IsIsoscalar`: the nucleus has as many protons as
  neutrons, `2 Z = A`.
* `EpsilonEridani.Particles.Nuclei.Nucleus.proton`, `neutron`, `deuteron`, `carbon12`,
  `lead208`: the worked instances.

## Main statements

* `EpsilonEridani.Particles.Nuclei.Nucleus.protonNumber_add_neutronNumber`: `Z + N = A`.
* `EpsilonEridani.Particles.Nuclei.Nucleus.cast_massNumber_pos`: `0 < A` after casting to an
  ordered semiring such as `ℝ`.
* `EpsilonEridani.Particles.Nuclei.Nucleus.one_le_cast_massNumber`: `1 ≤ A` after the same cast.
* `EpsilonEridani.Particles.Nuclei.Nucleus.isIsoscalar_iff_protonNumber_eq_neutronNumber`: a
  nucleus is isoscalar exactly when `Z = N`.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
-/

public section

namespace EpsilonEridani
namespace Particles
namespace Nuclei

/-- A nucleus: a mass number `A` with `0 < A`, and a proton number `Z` with `Z ≤ A`. -/
@[ext]
structure Nucleus where
  /-- The mass number `A`, the number of nucleons. -/
  massNumber : ℕ
  /-- The proton number `Z`. -/
  protonNumber : ℕ
  /-- A nucleus has at least one nucleon. -/
  massNumber_pos : 0 < massNumber
  /-- The proton number does not exceed the mass number. -/
  protonNumber_le_massNumber : protonNumber ≤ massNumber

namespace Nucleus

variable (nuc : Nucleus)

/-- The neutron number `N = A - Z`. -/
def neutronNumber : ℕ := nuc.massNumber - nuc.protonNumber

lemma neutronNumber_def : nuc.neutronNumber = nuc.massNumber - nuc.protonNumber := (rfl)

/-- The proton and neutron numbers add up to the mass number. -/
@[simp]
theorem protonNumber_add_neutronNumber : nuc.protonNumber + nuc.neutronNumber = nuc.massNumber :=
  Nat.add_sub_cancel' nuc.protonNumber_le_massNumber

lemma neutronNumber_le_massNumber : nuc.neutronNumber ≤ nuc.massNumber :=
  Nat.sub_le _ _

/-- Cast into any additive group with one, the neutron number is `A - Z`; the subtraction no
longer truncates, since `Z ≤ A`. -/
@[simp, norm_cast]
lemma cast_neutronNumber {α : Type*} [AddGroupWithOne α] :
    (nuc.neutronNumber : α) = nuc.massNumber - nuc.protonNumber :=
  Nat.cast_sub nuc.protonNumber_le_massNumber

/-- The mass number of a nucleus is positive in any nontrivial ordered semiring, for instance
as a real number. -/
lemma cast_massNumber_pos {α : Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    [Nontrivial α] : (0 : α) < nuc.massNumber :=
  Nat.cast_pos.2 nuc.massNumber_pos

/-- The mass number of a nucleus is at least one in any ordered additive monoid with one of
characteristic zero, for instance as a real number. -/
lemma one_le_cast_massNumber {α : Type*} [AddMonoidWithOne α] [PartialOrder α]
    [AddLeftMono α] [ZeroLEOneClass α] [CharZero α] : (1 : α) ≤ nuc.massNumber :=
  Nat.one_le_cast.2 nuc.massNumber_pos

/-- The mass number of a nucleus is nonzero. As a simp lemma it also discharges `(A : α) ≠ 0`
for a cast into a characteristic-zero type, which `simp` first reduces to `A ≠ 0`. -/
@[simp]
lemma massNumber_ne_zero : nuc.massNumber ≠ 0 :=
  nuc.massNumber_pos.ne'

/-- A nucleus has at least one nucleon, so one without protons has neutrons. -/
lemma neutronNumber_ne_zero_of_protonNumber_eq_zero (h : nuc.protonNumber = 0) :
    nuc.neutronNumber ≠ 0 := by
  have := nuc.protonNumber_add_neutronNumber
  have := nuc.massNumber_ne_zero
  omega

/-- A nucleus without protons has a nonzero neutron number in any characteristic-zero type, for
instance as a real number. -/
lemma cast_neutronNumber_ne_zero_of_protonNumber_eq_zero {α : Type*} [AddMonoidWithOne α]
    [CharZero α] (h : nuc.protonNumber = 0) : (nuc.neutronNumber : α) ≠ 0 :=
  Nat.cast_ne_zero.2 (nuc.neutronNumber_ne_zero_of_protonNumber_eq_zero h)

/-- A nucleus is *isoscalar* when it has equally many protons and neutrons, `2 Z = A`. -/
def IsIsoscalar : Prop := 2 * nuc.protonNumber = nuc.massNumber

lemma isIsoscalar_def : nuc.IsIsoscalar ↔ 2 * nuc.protonNumber = nuc.massNumber := Iff.rfl

instance : DecidablePred IsIsoscalar := fun nuc =>
  decidable_of_iff (2 * nuc.protonNumber = nuc.massNumber) nuc.isIsoscalar_def.symm

/-- A nucleus is isoscalar exactly when its proton and neutron numbers agree. -/
theorem isIsoscalar_iff_protonNumber_eq_neutronNumber :
    nuc.IsIsoscalar ↔ nuc.protonNumber = nuc.neutronNumber := by
  have := nuc.protonNumber_add_neutronNumber
  rw [isIsoscalar_def]
  omega

/-- A nucleus is isoscalar exactly when its proton and neutron numbers agree after a cast into a
characteristic-zero type, for instance as real numbers. -/
theorem isIsoscalar_iff_cast_protonNumber_eq_cast_neutronNumber {α : Type*}
    [AddMonoidWithOne α] [CharZero α] :
    nuc.IsIsoscalar ↔ (nuc.protonNumber : α) = nuc.neutronNumber := by
  rw [isIsoscalar_iff_protonNumber_eq_neutronNumber, Nat.cast_inj]

/-- A nucleus is isoscalar exactly when its proton fraction `Z / A`, cast into a
characteristic-zero field, for instance the reals, is one half. -/
theorem isIsoscalar_iff_cast_protonNumber_div_cast_massNumber_eq_inv_two {α : Type*} [Field α]
    [CharZero α] : nuc.IsIsoscalar ↔ (nuc.protonNumber : α) / nuc.massNumber = 2⁻¹ := by
  -- Clear the denominator `A ≠ 0`, then compare `2 Z = A` with `Z = 2⁻¹ A` in `α`.
  rw [isIsoscalar_def, div_eq_iff (by simp), ← Nat.cast_inj (R := α)]
  push_cast
  constructor <;> intro h
  · simp [← h]
  · simp [h]

/-- A nucleus that is not isoscalar has a nonzero proton excess `Z - N` in any
characteristic-zero additive group, for instance as a real number. -/
lemma cast_protonNumber_sub_cast_neutronNumber_ne_zero {α : Type*} [AddGroupWithOne α]
    [CharZero α] (h : ¬nuc.IsIsoscalar) : (nuc.protonNumber : α) - nuc.neutronNumber ≠ 0 :=
  sub_ne_zero.2 (mt (nuc.isIsoscalar_iff_cast_protonNumber_eq_cast_neutronNumber).2 h)

/-! ### Worked instances -/

/-- The free proton, `A = Z = 1`. -/
def proton : Nucleus := ⟨1, 1, Nat.one_pos, Nat.le_refl 1⟩

/-- The free neutron, `A = 1`, `Z = 0`. -/
def neutron : Nucleus := ⟨1, 0, Nat.one_pos, Nat.zero_le _⟩

/-- The deuteron, `A = 2`, `Z = 1`: the lightest isoscalar nucleus. -/
def deuteron : Nucleus := ⟨2, 1, Nat.two_pos, by decide⟩

/-- Carbon-12, `A = 12`, `Z = 6`. -/
def carbon12 : Nucleus := ⟨12, 6, by decide, by decide⟩

/-- Lead-208, `A = 208`, `Z = 82`: a heavy nucleus with a large neutron excess. -/
def lead208 : Nucleus := ⟨208, 82, by decide, by decide⟩

@[simp] lemma proton_massNumber : proton.massNumber = 1 := (rfl)
@[simp] lemma proton_protonNumber : proton.protonNumber = 1 := (rfl)
@[simp] lemma neutron_massNumber : neutron.massNumber = 1 := (rfl)
@[simp] lemma neutron_protonNumber : neutron.protonNumber = 0 := (rfl)
@[simp] lemma deuteron_massNumber : deuteron.massNumber = 2 := (rfl)
@[simp] lemma deuteron_protonNumber : deuteron.protonNumber = 1 := (rfl)
@[simp] lemma carbon12_massNumber : carbon12.massNumber = 12 := (rfl)
@[simp] lemma carbon12_protonNumber : carbon12.protonNumber = 6 := (rfl)
@[simp] lemma lead208_massNumber : lead208.massNumber = 208 := (rfl)
@[simp] lemma lead208_protonNumber : lead208.protonNumber = 82 := (rfl)

@[simp] lemma proton_neutronNumber : proton.neutronNumber = 0 := (rfl)
@[simp] lemma neutron_neutronNumber : neutron.neutronNumber = 1 := (rfl)
@[simp] lemma deuteron_neutronNumber : deuteron.neutronNumber = 1 := (rfl)
@[simp] lemma carbon12_neutronNumber : carbon12.neutronNumber = 6 := (rfl)
@[simp] lemma lead208_neutronNumber : lead208.neutronNumber = 126 := (rfl)

/-- The deuteron is isoscalar. -/
@[simp]
theorem isIsoscalar_deuteron : deuteron.IsIsoscalar := by decide

/-- Carbon-12 is isoscalar. -/
@[simp]
theorem isIsoscalar_carbon12 : carbon12.IsIsoscalar := by decide

/-- The free proton is not isoscalar. -/
@[simp]
theorem not_isIsoscalar_proton : ¬proton.IsIsoscalar := by decide

/-- The free neutron is not isoscalar. -/
@[simp]
theorem not_isIsoscalar_neutron : ¬neutron.IsIsoscalar := by decide

/-- Lead-208 is not isoscalar. -/
@[simp]
theorem not_isIsoscalar_lead208 : ¬lead208.IsIsoscalar := by decide

end Nucleus

end Nuclei
end Particles
end EpsilonEridani
