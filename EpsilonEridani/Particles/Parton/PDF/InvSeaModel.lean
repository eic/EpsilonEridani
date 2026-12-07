/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Flavor
public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# A density with a `1/x` sea

A sea that rises like `1/x` at small `x` has no zeroth moment: `1/x` is not integrable on the
unit interval. Differences of such densities can still be integrable, when the `1/x` rises
cancel. `invSeaModelPdf a` is a density over the light-flavour partons in which every species is
`1/x` plus a constant on the unit interval, the constant being `invSeaModelShift a`. Its nonsinglet
differences are therefore constants: `q_i - qbar_i` integrates to `2`, `1` and `0` for `u`, `d`
and `s`, and the light-sea asymmetry is `dbar - ubar = a`. No species is integrable, so the model
is not regular and each of its valence numbers, a difference of two zeroth moments that do not
exist, is `0`. The model is the witness that a density can have integrable nonsinglet
differences while no species is integrable: `PDF.Regularity` is strictly stronger than what sum
rules on differences, such as the Gottfried sum rule, require.

## Main definitions

* `invSeaModelShift`: the constant each species carries on top of its `1/x` rise.
* `invSeaModelPdf`: a density with a `1/x` rise in every species and a sea asymmetry `a`.

## Main statements

* `isPartonDensity_invSeaModelPdf`: for `0 ≤ a` it is a parton density.
* `intervalIntegrable_invSeaModelPdf_sub`, `integral_invSeaModelPdf_sub`: the difference of any
  two species is integrable on the unit interval, with integral the difference of their shifts.
* `not_intervalIntegrable_invSeaModelPdf`, `not_regularity_invSeaModelPdf`: no species is
  integrable on the unit interval, so the density is not regular.
* `valenceNumber_invSeaModelPdf`: every valence number of the model is `0`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open MeasureTheory
open LightFlavor

/-- The constant that each species of `invSeaModelPdf a` carries on top of its `1/x` rise: `2` for
the up quark, `1 + a` for the down quark, `a` for the down antiquark and `0` otherwise. -/
def invSeaModelShift (a : ℝ) : Species LightFlavor → ℝ
  | .quark .u => 2
  | .quark .d => 1 + a
  | .antiquark .d => a
  | _ => 0

@[simp]
lemma invSeaModelShift_quark_u (a : ℝ) : invSeaModelShift a (.quark .u) = 2 :=
  (rfl)

@[simp]
lemma invSeaModelShift_quark_d (a : ℝ) : invSeaModelShift a (.quark .d) = 1 + a :=
  (rfl)

@[simp]
lemma invSeaModelShift_antiquark_d (a : ℝ) : invSeaModelShift a (.antiquark .d) = a :=
  (rfl)

@[simp]
lemma invSeaModelShift_antiquark_u (a : ℝ) : invSeaModelShift a (.antiquark .u) = 0 :=
  (rfl)

@[simp]
lemma invSeaModelShift_quark_s (a : ℝ) : invSeaModelShift a (.quark .s) = 0 :=
  (rfl)

@[simp]
lemma invSeaModelShift_antiquark_s (a : ℝ) : invSeaModelShift a (.antiquark .s) = 0 :=
  (rfl)

@[simp]
lemma invSeaModelShift_gluon (a : ℝ) : invSeaModelShift a (.gluon) = 0 :=
  (rfl)

/-- For a nonnegative sea asymmetry `a`, every shift of `invSeaModelPdf a` is nonnegative. -/
lemma invSeaModelShift_nonneg {a : ℝ} (ha : 0 ≤ a) (s : Species LightFlavor) :
    0 ≤ invSeaModelShift a s := by
  rcases s with (_ | _ | _) | (_ | _ | _) | _ <;> simp <;> linarith

/-- **A density with a `1/x` sea.** Every species has the density `1/x` on the unit interval,
on top of which it carries the constant `invSeaModelShift a`: `2` and `1 + a` for the up and
down quarks and `a` for the down antiquark. The nonsinglet differences are constants there:
`q_i - qbar_i` integrates to `2`, `1` and `0` on the unit interval for `u`, `d` and `s`, and the
light-sea asymmetry is `dbar - ubar = a`. The densities themselves have no zeroth moment: they are
not integrable on the unit interval (`not_intervalIntegrable_invSeaModelPdf`). So
`valenceNumber` of this model, a difference of two zeroth `mellinMoment`s, is `0` for every
flavour (`valenceNumber_invSeaModelPdf`), and the model is not regular
(`not_regularity_invSeaModelPdf`). -/
def invSeaModelPdf (a : ℝ) : Pdf (Species LightFlavor) := fun s x _ =>
  (Set.Icc (0 : ℝ) 1).indicator (fun x => x⁻¹ + invSeaModelShift a s) x

/-- Each species of `invSeaModelPdf a` is the indicator of the unit interval applied to `1/x`
plus its shift, at every scale. -/
lemma invSeaModelPdf_apply (a : ℝ) (s : Species LightFlavor) (x Q2 : ℝ) :
    invSeaModelPdf a s x Q2
      = (Set.Icc (0 : ℝ) 1).indicator (fun x => x⁻¹ + invSeaModelShift a s) x :=
  (rfl)

/-- On the unit interval, each species of `invSeaModelPdf a` is `1/x` plus its shift. -/
lemma invSeaModelPdf_apply_of_mem (a : ℝ) (s : Species LightFlavor) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    invSeaModelPdf a s x Q2 = x⁻¹ + invSeaModelShift a s := by
  rw [invSeaModelPdf_apply, Set.indicator_of_mem hx]

/-- Outside the unit interval, `invSeaModelPdf a` vanishes. -/
lemma invSeaModelPdf_eq_zero_of_notMem (a : ℝ) (s : Species LightFlavor) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) : invSeaModelPdf a s x Q2 = 0 := by
  rw [invSeaModelPdf_apply, Set.indicator_of_notMem hx]

/-- For a nonnegative sea asymmetry `a`, `invSeaModelPdf a` is a parton density. -/
theorem isPartonDensity_invSeaModelPdf {a : ℝ} (ha : 0 ≤ a) :
    IsPartonDensity (invSeaModelPdf a) where
  support s x Q2 hx := invSeaModelPdf_eq_zero_of_notMem a s
    (fun h => by rcases hx with hx | hx <;> linarith [h.1, h.2]) Q2
  nonneg s x Q2 h0 h1 := by
    rw [invSeaModelPdf_apply_of_mem a s ⟨h0, h1⟩]
    exact add_nonneg (inv_nonneg.2 h0) (invSeaModelShift_nonneg ha s)

/-- The `1/x` rise cancels in the difference of any two species of `invSeaModelPdf a`: on the unit
interval the difference is the difference of their shifts. -/
lemma eqOn_invSeaModelPdf_sub (a Q2 : ℝ) (s t : Species LightFlavor) :
    Set.EqOn (fun x => invSeaModelPdf a s x Q2 - invSeaModelPdf a t x Q2)
      (fun _ => invSeaModelShift a s - invSeaModelShift a t) (Set.uIcc 0 1) := fun x hx => by
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp only [invSeaModelPdf_apply_of_mem a _ hx, add_sub_add_left_eq_sub]

/-- The difference of any two species of `invSeaModelPdf a` is integrable on the unit interval. -/
theorem intervalIntegrable_invSeaModelPdf_sub (a Q2 : ℝ) (s t : Species LightFlavor) :
    IntervalIntegrable (fun x => invSeaModelPdf a s x Q2 - invSeaModelPdf a t x Q2) volume 0 1 :=
  (intervalIntegrable_congr ((eqOn_invSeaModelPdf_sub a Q2 s t).mono Set.uIoc_subset_uIcc)).2
    intervalIntegrable_const

/-- The difference of any two species of `invSeaModelPdf a` integrates over the unit interval to
the difference of their shifts. For `q_i - qbar_i` this is `2`, `1` and `0` for `u`, `d` and `s`,
and for `ubar - dbar` it is `-a`. -/
@[simp]
theorem integral_invSeaModelPdf_sub (a Q2 : ℝ) (s t : Species LightFlavor) :
    ∫ x in (0 : ℝ)..1, (invSeaModelPdf a s x Q2 - invSeaModelPdf a t x Q2)
      = invSeaModelShift a s - invSeaModelShift a t := by
  rw [intervalIntegral.integral_congr (eqOn_invSeaModelPdf_sub a Q2 s t),
    intervalIntegral.integral_const, sub_zero, one_smul]

/-- No species of `invSeaModelPdf a` is integrable on the unit interval: each is `1/x` plus a
constant there. -/
theorem not_intervalIntegrable_invSeaModelPdf (a Q2 : ℝ) (s : Species LightFlavor) :
    ¬ IntervalIntegrable (fun x => invSeaModelPdf a s x Q2) volume 0 1 := by
  intro h
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (h.sub (intervalIntegrable_const (c := invSeaModelShift a s))).congr fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      simp only [invSeaModelPdf_apply_of_mem a s (Set.Ioc_subset_Icc_self hx), add_sub_cancel_right]
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h01 | h0
  · exact zero_ne_one h01
  · exact h0 (Set.left_mem_uIcc)

/-- `invSeaModelPdf a` is not a regular density: its up antiquark density is not integrable on the
unit interval. -/
theorem not_regularity_invSeaModelPdf (a : ℝ) : ¬ Regularity (invSeaModelPdf a) := fun h =>
  not_intervalIntegrable_invSeaModelPdf a 0 (.antiquark u) (h.intervalIntegrable _ 0 0 1)

/-- Every valence number of `invSeaModelPdf a` is `0`: its zeroth moments do not exist, so each
`mellinMoment` in `valenceNumber` is `0`, although `q_i - qbar_i` integrates to `2` and
`1` for `u` and `d`. -/
@[simp]
theorem valenceNumber_invSeaModelPdf (a : ℝ) (i : LightFlavor) (Q2 : ℝ) :
    valenceNumber (invSeaModelPdf a) i Q2 = 0 := by
  simp only [valenceNumber_def, mellinMoment_eq_intervalIntegral, pow_zero, one_mul,
    intervalIntegral.integral_undef (not_intervalIntegrable_invSeaModelPdf a Q2 _), sub_self]

end PDF
end Parton
end Particles
end EpsilonEridani
