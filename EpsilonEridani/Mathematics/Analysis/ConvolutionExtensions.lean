/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convolution

/-!
# Integrability of a function of a difference on a rectangle

A function `g` integrable on `[a - d, b - c]` gives, through the difference `u - v`, a function
`(u, v) ↦ g (u - v)` integrable on the rectangle `[a, b] × [c, d]`. It is the convolution
integrand of the constant `1` with `g` cut off to `[a - d, b - c]`
(`MeasureTheory.Integrable.convolution_integrand`), restricted to the rectangle.

## Main statements

* `MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc`: `(u, v) ↦ g (u - v)` is integrable on
  `[a, b] × [c, d]` when `g` is integrable on `[a - d, b - c]`.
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
