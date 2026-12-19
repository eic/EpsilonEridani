/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Convolution

/-!
# Integrability of `|t| ^ s` and of the diagonal singularity `|u - v| ^ s`

Mathlib proves that `t ↦ t ^ s` is interval integrable for `-1 < s`
(`intervalIntegral.intervalIntegrable_rpow'`). For `t < 0` the real power `t ^ s` is not `|t| ^ s`,
so the even function `t ↦ |t| ^ s` needs its own statement. Integrated along a difference, it
gives the integrability of the diagonal singularity `|u - v| ^ s` on a square, which is the
singularity of the difference quotient of a Hölder function of exponent `s + 1`.

## Main statements

* `intervalIntegral.intervalIntegrable_abs_rpow`: `t ↦ |t| ^ s` is interval integrable for
  `-1 < s`.
* `integrable_abs_sub_rpow_prod_Icc`: `(u, v) ↦ |u - v| ^ s` is integrable on the square
  `[a, b] × [a, b]` for `-1 < s`.
-/

public section

open MeasureTheory Set

namespace intervalIntegral

/-- `t ↦ |t| ^ s` is interval integrable for `-1 < s`. -/
theorem intervalIntegrable_abs_rpow {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t| ^ s) volume a b := by
  -- On each side of `0`, `|t| ^ s` is `t ^ s` or `(-t) ^ s`.
  have h (c : ℝ) : IntervalIntegrable (fun t : ℝ => |t| ^ s) volume 0 c := by
    rcases le_total 0 c with hc | hc
    · refine (intervalIntegrable_rpow' hs).congr fun t ht => ?_
      rw [uIoc_of_le hc] at ht
      simp only [abs_of_pos ht.1]
    · have := (intervalIntegrable_rpow' (a := 0) (b := -c) hs).comp_sub_left 0
      simp only [zero_sub, sub_zero, neg_neg] at this
      refine this.congr fun t ht => ?_
      rw [uIoc_of_ge hc] at ht
      simp only [abs_of_nonpos ht.2]
  exact (h a).symm.trans (h b)

end intervalIntegral

/-- The diagonal singularity `(u, v) ↦ |u - v| ^ s` is integrable on the square `[a, b] × [a, b]`
for `-1 < s`. -/
theorem integrable_abs_sub_rpow_prod_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  -- `|u - v| ^ s` is the convolution integrand of `1` with `|t| ^ s` cut off to `[a - b, b - a]`.
  have hg : Integrable ((Icc (a - b) (b - a)).indicator fun t => |t| ^ s) :=
    (integrable_indicator_iff measurableSet_Icc).2 <|
      ((intervalIntegrable_iff' (by simp)).1
        (intervalIntegral.intervalIntegrable_abs_rpow hs _ _)).mono_set Icc_subset_uIcc
  have h₁ : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc a b)) :=
    integrable_const _
  have h := (h₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg).restrict
    (s := Icc a b ×ˢ univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p h₁ h₂
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  exact indicator_of_mem (show p.1 - p.2 ∈ Icc (a - b) (b - a) from
    ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) _
