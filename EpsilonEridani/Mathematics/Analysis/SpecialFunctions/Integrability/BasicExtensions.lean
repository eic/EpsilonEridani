/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integrability of a function of a difference on a rectangle, and of `|u - v| ^ s`

A function `g` integrable on `[a - d, b - c]` gives, through the difference `u - v`, a function
`(u, v) ↦ g (u - v)` integrable on the rectangle `[a, b] × [c, d]`. Applied to `|t| ^ s`, which is
integrable on bounded sets for `-1 < s` (`TauCeti.integrableOn_norm_sub_rpow_of_isBounded`), this
gives the integrability of the diagonal singularity `|u - v| ^ s` on a rectangle, which is the
singularity of the difference quotient of a Hölder function of exponent `s + 1`.

## Main statements

* `MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc`: `(u, v) ↦ g (u - v)` is integrable on
  `[a, b] × [c, d]` when `g` is integrable on `[a - d, b - c]`.
* `integrableOn_rpow_Icc`, `integrableOn_abs_sub_rpow_Icc`, `integrableOn_sub_rpow_Icc`: the powers
  `x ^ s`, `|u - x| ^ s` and `(b - x) ^ s` are integrable on `[a, b]` for `-1 < s`.
* `integrable_abs_sub_rpow_prod_Icc`: `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
  `[a, b] × [c, d]` for `-1 < s`.
-/

public section

open MeasureTheory Set

/-- A function `g` integrable on `[a - d, b - c]` gives a function `(u, v) ↦ g (u - v)` integrable
on the rectangle `[a, b] × [c, d]`. -/
theorem MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc (a - d) (b - c))) :
    Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  have hg' : Integrable ((Icc (a - d) (b - c)).indicator g) :=
    (integrable_indicator_iff measurableSet_Icc).2 hg
  -- The norm of `g` cut off to `[a - d, b - c]`, along `u - v`, is the convolution integrand of
  -- `1` with that norm.
  have h₁ : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc c d)) :=
    integrable_const _
  have hn := h₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg'.norm
  simp only [ContinuousLinearMap.mul_apply', one_mul] at hn
  have h := ((integrable_norm_iff (hg'.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_of_right_invariant volume _))).1 hn).restrict
    (s := Icc a b ×ˢ univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p h₁ h₂
  exact indicator_of_mem (show p.1 - p.2 ∈ Icc (a - d) (b - c) from
    ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) _

/-- `x ↦ x ^ s` is integrable on `[a, b]` for `-1 < s`: the `IntegrableOn` form of
`intervalIntegral.intervalIntegrable_rpow'`. -/
theorem integrableOn_rpow_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ s) (Icc a b) :=
  ((intervalIntegrable_iff' (by simp)).1 (intervalIntegral.intervalIntegrable_rpow' hs)).mono_set
    Icc_subset_uIcc

/-- The singularity `v ↦ |u - v| ^ s` is integrable on `[a, b]` for `-1 < s`. -/
theorem integrableOn_abs_sub_rpow_Icc {s : ℝ} (hs : -1 < s) (u a b : ℝ) :
    IntegrableOn (fun v : ℝ => |u - v| ^ s) (Icc a b) := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.integrableOn_norm_sub_rpow_of_isBounded (E := ℝ) (mu := volume) (by simpa using hs)
      (Metric.isBounded_Icc a b) u

/-- `x ↦ (b - x) ^ s` is integrable on `[a, b]` for `-1 < s`. -/
theorem integrableOn_sub_rpow_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (fun x : ℝ => (b - x) ^ s) (Icc a b) :=
  (integrableOn_abs_sub_rpow_Icc hs b a b).congr_fun
    (fun x hx => by simp only [abs_of_nonneg (sub_nonneg.2 hx.2)]) measurableSet_Icc

/-- The diagonal singularity `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
`[a, b] × [c, d]` for `-1 < s`. -/
theorem integrable_abs_sub_rpow_prod_Icc {s : ℝ} (hs : -1 < s) (a b c d : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  simpa only [zero_sub, abs_neg] using
    (integrableOn_abs_sub_rpow_Icc hs 0 (a - d) (b - c)).integrable_comp_sub_prod_Icc
