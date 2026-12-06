/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Bounds

/-!
# Rapidity measured from a reference momentum fraction

The rapidity of a momentum fraction `x`, measured from a reference `x₀`, is

```
Y = log (x₀ / x),
```

the logarithm of the inverse momentum fraction measured from a fixed reference `x₀ ≠ 0`.
Rapidity then increases towards small `x`; it is distinct from the logarithm of the hard scale,
`log (Q² / Q₀²)`, which is the evolution variable of collinear factorisation. The reference
`x₀ = 1` recovers the convention `Y = log (1 / x) = -log x` (`rapidity_one_left`) stated in
`EpsilonEridani.QFT.Factorization.Evolution.SmallX` for BFKL and Balitsky-Kovchegov evolution.

This file defines `rapidity x₀ x` and proves its order, limit and inversion properties.
`rapidity` is a total function of `x₀` and `x`, and takes junk values off the physical region
(through `Real.log 0 = 0` and division by zero, e.g. `rapidity 0 x = 0` for every `x`), which is
why the lemmas below carry hypotheses such as `x₀ ≠ 0` and `0 < x`. Since `Real.log` takes
absolute values, a negative reference behaves like `|x₀|` and a negative `x` like `|x|`; hence
the order lemmas need only `x₀ ≠ 0`, while statements comparing `x` with `x₀` need `0 < x₀`.
For a reference `x₀ ≠ 0`:

* it is strictly antitone in `x` on `x > 0`, and tends to `+∞` as `x → 0⁺`;
* the reference point only shifts it by a constant, through the chain rule
  `rapidity x₀ x₁ + rapidity x₁ x = rapidity x₀ x`, so rapidity *differences* do not depend on the
  choice of `x₀`;
* for `x₀ > 0`, `x ↦ rapidity x₀ x` on `x > 0` is inverted by `Y ↦ x₀ exp (-Y)`;
* on the physical region of deep-inelastic scattering, where `0 < x ≤ 1`, the rapidity of the
  Bjorken variable is at least `log x₀` (for every `x₀`), and ordering in rapidity is reverse
  ordering in `x`.

## Main definitions

* `SmallX.rapidity`: the rapidity `log (x₀ / x)` of a momentum fraction `x`.

## Main results

* `SmallX.strictAntiOn_rapidity`: for `x₀ ≠ 0`, rapidity is strictly antitone on `x > 0`.
* `SmallX.rapidity_add_rapidity`: the chain rule for a change of reference.
* `SmallX.rapidity_mul_exp_neg` and `SmallX.mul_exp_neg_rapidity`: rapidity and `Y ↦ x₀ e^{-Y}`
  are mutually inverse.
* `SmallX.tendsto_rapidity_nhdsGT_zero`: rapidity grows without bound as `x → 0⁺`.
* `SmallX.log_le_rapidity`: on `0 < x ≤ 1` the rapidity is at least `log x₀`.
* `SmallX.rapidity_pos_iff` and `SmallX.rapidity_nonneg_iff`: the sign of the rapidity of a
  positive momentum fraction compares it with a positive reference.
* `DisKinematics.BasicAssumptions.log_le_rapidity_xBj` and
  `DisKinematics.BasicAssumptions.rapidity_xBj_lt_rapidity_xBj_iff_gt` (with its non-strict
  partner `rapidity_xBj_le_rapidity_xBj_iff_ge`): rapidity on the physical region of
  deep-inelastic scattering.

## References

* Y. V. Kovchegov and E. Levin, *Quantum Chromodynamics at High Energy*, Cambridge University
  Press (2012), chapter 3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Filter Topology

/-- The rapidity `Y = log (x₀ / x)` of the momentum fraction `x`, measured from the reference
momentum fraction `x₀`. For `x₀ ≠ 0` it increases towards small `x > 0`; off that region it takes
junk values (for instance `rapidity 0 x = 0`). -/
def rapidity (x₀ x : ℝ) : ℝ := Real.log (x₀ / x)

lemma rapidity_def (x₀ x : ℝ) : rapidity x₀ x = Real.log (x₀ / x) := (rfl)

/-- At the junk reference `x₀ = 0` every momentum fraction has rapidity zero. -/
@[simp] lemma rapidity_zero_left (x : ℝ) : rapidity 0 x = 0 := by
  rw [rapidity_def, zero_div, Real.log_zero]

/-- The junk momentum fraction `x = 0` has rapidity zero. -/
@[simp] lemma rapidity_zero_right (x₀ : ℝ) : rapidity x₀ 0 = 0 := by
  rw [rapidity_def, div_zero, Real.log_zero]

/-- Measured from the reference `x₀ = 1`, the rapidity is `Y = log (1 / x) = -log x`. -/
@[simp] lemma rapidity_one_left (x : ℝ) : rapidity 1 x = -Real.log x := by
  rw [rapidity_def, one_div, Real.log_inv]

/-- The momentum fraction `x = 1` has rapidity `log x₀`. -/
@[simp] lemma rapidity_one_right (x₀ : ℝ) : rapidity x₀ 1 = Real.log x₀ := by
  rw [rapidity_def, div_one]

/-- Away from zero, the rapidity splits as `log x₀ - log x`. -/
lemma rapidity_eq_log_sub_log {x₀ x : ℝ} (hx₀ : x₀ ≠ 0) (hx : x ≠ 0) :
    rapidity x₀ x = Real.log x₀ - Real.log x := by
  rw [rapidity_def, Real.log_div hx₀ hx]

/-- The reference momentum fraction has rapidity zero. -/
@[simp] lemma rapidity_self (x : ℝ) : rapidity x x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact rapidity_zero_left 0
  · rw [rapidity_def, div_self hx, Real.log_one]

/-- The chain rule for rapidities: measuring from `x₀` is measuring from `x₁` and then adding the
rapidity of `x₁` measured from `x₀`. In particular a change of reference shifts every rapidity by
the same constant. -/
lemma rapidity_add_rapidity {x₀ x₁ x : ℝ} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hx : x ≠ 0) :
    rapidity x₀ x₁ + rapidity x₁ x = rapidity x₀ x := by
  rw [rapidity_eq_log_sub_log hx₀ hx₁, rapidity_eq_log_sub_log hx₁ hx,
    rapidity_eq_log_sub_log hx₀ hx]
  ring

/-- Rapidity differences do not depend on the reference momentum fraction. -/
lemma rapidity_sub_rapidity {x₀ x x' : ℝ} (hx₀ : x₀ ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    rapidity x₀ x - rapidity x₀ x' = rapidity x' x := by
  rw [← rapidity_add_rapidity hx₀ hx' hx]
  ring

/-- For a reference `x₀ ≠ 0`, rapidity is strictly antitone in the momentum fraction on `x > 0`.
(At the junk reference `x₀ = 0` it is constant, `rapidity 0 x = 0`.) -/
lemma strictAntiOn_rapidity {x₀ : ℝ} (hx₀ : x₀ ≠ 0) : StrictAntiOn (rapidity x₀) (Set.Ioi 0) := by
  intro x hx x' hx' hlt
  rw [rapidity_eq_log_sub_log hx₀ (ne_of_gt hx), rapidity_eq_log_sub_log hx₀ (ne_of_gt hx')]
  have := Real.log_lt_log (Set.mem_Ioi.1 hx) hlt
  linarith

/-- Rapidity reverses the strict order of positive momentum fractions: for `x₀ ≠ 0`,
`rapidity x₀ x < rapidity x₀ x'` exactly when `x' < x`. -/
lemma rapidity_lt_rapidity_iff_gt {x₀ x x' : ℝ} (hx₀ : x₀ ≠ 0) (hx : 0 < x) (hx' : 0 < x') :
    rapidity x₀ x < rapidity x₀ x' ↔ x' < x :=
  (strictAntiOn_rapidity hx₀).lt_iff_gt hx hx'

/-- Rapidity reverses the order of positive momentum fractions: for `x₀ ≠ 0`,
`rapidity x₀ x ≤ rapidity x₀ x'` exactly when `x' ≤ x`. -/
lemma rapidity_le_rapidity_iff_ge {x₀ x x' : ℝ} (hx₀ : x₀ ≠ 0) (hx : 0 < x) (hx' : 0 < x') :
    rapidity x₀ x ≤ rapidity x₀ x' ↔ x' ≤ x :=
  (strictAntiOn_rapidity hx₀).le_iff_ge hx hx'

/-- A positive momentum fraction has positive rapidity exactly when it lies below the positive
reference. -/
lemma rapidity_pos_iff {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) : 0 < rapidity x₀ x ↔ x < x₀ := by
  rw [← rapidity_self x₀, rapidity_lt_rapidity_iff_gt hx₀.ne' hx₀ hx]

/-- A positive momentum fraction has non-negative rapidity exactly when it lies at or below the
positive reference. -/
lemma rapidity_nonneg_iff {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) : 0 ≤ rapidity x₀ x ↔ x ≤ x₀ := by
  rw [← rapidity_self x₀, rapidity_le_rapidity_iff_ge hx₀.ne' hx₀ hx]

/-- On `0 < x ≤ 1` the rapidity is at least `log x₀`. -/
lemma log_le_rapidity (x₀ : ℝ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.log x₀ ≤ rapidity x₀ x := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [Real.log_zero, rapidity_zero_left]
  · calc Real.log x₀ = rapidity x₀ 1 := (rapidity_one_right x₀).symm
      _ ≤ rapidity x₀ x := (rapidity_le_rapidity_iff_ge hx₀ one_pos hx).2 hx1

/-- The momentum fraction at rapidity `Y` is `x₀ e^{-Y}`. -/
@[simp] lemma rapidity_mul_exp_neg {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (Y : ℝ) :
    rapidity x₀ (x₀ * Real.exp (-Y)) = Y := by
  rw [rapidity_def, div_mul_cancel_left₀ hx₀, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- A positive momentum fraction is recovered from its rapidity as `x = x₀ e^{-Y}`. -/
@[simp] lemma mul_exp_neg_rapidity {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    x₀ * Real.exp (-rapidity x₀ x) = x := by
  rw [rapidity_def, Real.exp_neg, Real.exp_log (div_pos hx₀ hx), inv_div,
    mul_div_cancel₀ _ hx₀.ne']

/-- Rapidity grows without bound towards small momentum fraction. -/
lemma tendsto_rapidity_nhdsGT_zero {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Tendsto (rapidity x₀) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun x => Real.log x₀ - Real.log x) (𝓝[>] 0) atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atTop_iff.2 Real.tendsto_log_nhdsGT_zero)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (rapidity_eq_log_sub_log hx₀ (ne_of_gt hx)).symm

end SmallX

namespace Scattering.DIS.Kinematics.DisKinematics.BasicAssumptions

open SmallX

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- On the physical region of deep-inelastic scattering, where `0 < x ≤ 1`, the rapidity of the
Bjorken variable is at least `log x₀`. -/
lemma log_le_rapidity_xBj {g : Bilin V} {K : DisKinematics V} (h : BasicAssumptions g K)
    (x₀ : ℝ) : Real.log x₀ ≤ rapidity x₀ (K.xBj g) :=
  log_le_rapidity x₀ h.xBj_pos h.xBj_le_one

/-- On the physical region of deep-inelastic scattering and for a reference `x₀ ≠ 0`, ordering two
configurations by the rapidity of their Bjorken variables reverses their ordering in `xBj`. -/
lemma rapidity_xBj_lt_rapidity_xBj_iff_gt {g g' : Bilin V} {K K' : DisKinematics V}
    (h : BasicAssumptions g K) (h' : BasicAssumptions g' K') {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    rapidity x₀ (K.xBj g) < rapidity x₀ (K'.xBj g') ↔ K'.xBj g' < K.xBj g :=
  rapidity_lt_rapidity_iff_gt hx₀ h.xBj_pos h'.xBj_pos

/-- On the physical region of deep-inelastic scattering and for a reference `x₀ ≠ 0`, the
non-strict ordering of two configurations by the rapidity of their Bjorken variables reverses
their ordering in `xBj`. -/
lemma rapidity_xBj_le_rapidity_xBj_iff_ge {g g' : Bilin V} {K K' : DisKinematics V}
    (h : BasicAssumptions g K) (h' : BasicAssumptions g' K') {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    rapidity x₀ (K.xBj g) ≤ rapidity x₀ (K'.xBj g') ↔ K'.xBj g' ≤ K.xBj g :=
  rapidity_le_rapidity_iff_ge hx₀ h.xBj_pos h'.xBj_pos

end Scattering.DIS.Kinematics.DisKinematics.BasicAssumptions

end QFT
end EpsilonEridani
