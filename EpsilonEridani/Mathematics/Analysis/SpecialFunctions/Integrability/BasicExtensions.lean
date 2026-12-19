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
* `integrable_abs_sub_rpow_prod_Icc`: `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
  `[a, b] × [c, d]` for `-1 < s`.
-/

public section

open MeasureTheory Set

/-- A function `g` integrable on `[a - d, b - c]` gives a function `(u, v) ↦ g (u - v)` integrable
on the rectangle `[a, b] × [c, d]`. -/
theorem MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc (a - d) (b - c))) :
    Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  -- `g (u - v)` is the convolution integrand of `1` with `g` cut off to `[a - d, b - c]`.
  have hg' : Integrable ((Icc (a - d) (b - c)).indicator g) :=
    (integrable_indicator_iff measurableSet_Icc).2 hg
  have h₁ : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc c d)) :=
    integrable_const _
  have h := (h₁.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg').restrict
    (s := Icc a b ×ˢ univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p h₁ h₂
  simp only [ContinuousLinearMap.lsmul_apply, one_smul]
  exact indicator_of_mem (show p.1 - p.2 ∈ Icc (a - d) (b - c) from
    ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) _

/-- The diagonal singularity `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
`[a, b] × [c, d]` for `-1 < s`. -/
theorem integrable_abs_sub_rpow_prod_Icc {s : ℝ} (hs : -1 < s) (a b c d : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  have h := TauCeti.integrableOn_norm_sub_rpow_of_isBounded (E := ℝ) (mu := volume)
    (by simpa using hs) (Metric.isBounded_Icc (a - d) (b - c)) 0
  simp only [zero_sub, norm_neg, Real.norm_eq_abs] at h
  exact h.integrable_comp_sub_prod_Icc
