/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-!
# The scaled shear of the plane

For `a ≠ 0` the map `(x, y) ↦ (x, x + a * y)` of `ℝ × ℝ` is the composite of a rescaling of the
second coordinate by `a` (`MeasurableEquiv.mulLeft₀`) and Mathlib's shear `(x, y) ↦ (x, x + y)`
(`MeasurableEquiv.shearAddRight`, `MeasureTheory.measurePreserving_prod_add`). It is therefore a
measurable embedding (`measurableEmbedding_prod_add_mul`) that sends Lebesgue measure to `|a⁻¹|`
times itself (`measurePreserving_prod_add_mul`), which gives the change of variables
`∫ g (x, x + a * y) = |a⁻¹| • ∫ g` (`integral_comp_prod_add_mul`, which also holds for `a = 0`)
and the corresponding integrability criterion (`integrable_comp_prod_add_mul_iff`).

This is the two-dimensional substitution `x ↦ β + a α` that turns an integral along the lines
`x = β + a α` of the `(β, α)` plane into an integral over the `(β, x)` plane; the moments of a
generalized parton distribution built from a double distribution are computed with it.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- The scaled shear `(x, y) ↦ (x, x + a * y)` is Mathlib's shear `(x, y) ↦ (x, x + y)` after
the rescaling `(x, y) ↦ (x, a * y)` of the second coordinate. -/
private lemma prod_add_mul_eq_comp (a : ℝ) :
    (fun p : ℝ × ℝ => (p.1, p.1 + a * p.2))
      = (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) ∘ Prod.map id (a * ·) := by
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]

/-- For `a ≠ 0` the scaled shear `(x, y) ↦ (x, x + a * y)` is a measurable embedding. -/
lemma measurableEmbedding_prod_add_mul {a : ℝ} (ha : a ≠ 0) :
    MeasurableEmbedding fun p : ℝ × ℝ => (p.1, p.1 + a * p.2) := by
  -- Mathlib's shear equivalence is `(x, y) ↦ (x, x + y)`
  have hshear : ⇑(MeasurableEquiv.shearAddRight ℝ) = fun z : ℝ × ℝ => (z.1, z.1 + z.2) := by
    rw [MeasurableEquiv.shearAddRight, MeasurableEquiv.coe_mk]
    ext z <;> simp
  rw [prod_add_mul_eq_comp, ← hshear]
  exact (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding.comp
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_mulLeft₀ ha))

/-- For `a ≠ 0` the scaled shear `(x, y) ↦ (x, x + a * y)` sends Lebesgue measure on the plane
to `|a⁻¹|` times Lebesgue measure. -/
lemma measurePreserving_prod_add_mul {a : ℝ} (ha : a ≠ 0) :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 + a * p.2)) volume
      (ENNReal.ofReal |a⁻¹| • volume) := by
  -- the rescaling `(x, y) ↦ (x, a * y)` scales Lebesgue measure by `|a⁻¹|`
  have hS : MeasurePreserving (Prod.map id (a * ·)) (volume : Measure (ℝ × ℝ))
      (ENNReal.ofReal |a⁻¹| • volume) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_smul_right]
    exact (MeasurePreserving.id _).prod ⟨measurable_const_mul a, Real.map_volume_mul_left ha⟩
  -- the shear `(x, y) ↦ (x, x + y)` preserves Lebesgue measure, hence also its multiples
  have hA := (measurePreserving_prod_add (volume : Measure ℝ) volume).smul_measure
    (ENNReal.ofReal |a⁻¹|)
  rw [← Measure.volume_eq_prod] at hA
  -- the scaled shear is the shear after the rescaling
  rw [prod_add_mul_eq_comp]
  exact hA.comp hS

/-- For `a ≠ 0`, a function on the plane is integrable if and only if its composite with the
scaled shear `(x, y) ↦ (x, x + a * y)` is. -/
lemma integrable_comp_prod_add_mul_iff {E : Type*} [NormedAddCommGroup E] (g : ℝ × ℝ → E)
    {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun p : ℝ × ℝ => g (p.1, p.1 + a * p.2)) ↔ Integrable g := by
  rw [← integrable_smul_measure (μ := volume) (f := g) (c := ENNReal.ofReal |a⁻¹|)
    (by simp [ha]) ENNReal.ofReal_ne_top]
  exact (measurePreserving_prod_add_mul ha).integrable_comp_emb
    (measurableEmbedding_prod_add_mul ha)

/-- **Change of variables along the scaled shear.**
`∫ g (x, x + a * y) d(x, y) = |a⁻¹| • ∫ g`. For `a = 0` the identity is degenerate, not a
change of variables: the left side vanishes because the integrand is constant in `y` and
Lebesgue measure on the line is infinite, and the right side vanishes because `|0⁻¹| = 0`. -/
lemma integral_comp_prod_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ → E) (a : ℝ) :
    ∫ p : ℝ × ℝ, g (p.1, p.1 + a * p.2) = |a⁻¹| • ∫ q, g q := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- the integrand depends on `x` only, and the `y`-line has infinite measure
    simp only [zero_mul, add_zero, inv_zero, abs_zero, zero_smul]
    rw [Measure.volume_eq_prod, integral_fun_fst (fun x => g (x, x))]
    simp [measureReal_def]
  · rw [(measurePreserving_prod_add_mul ha).integral_comp (measurableEmbedding_prod_add_mul ha),
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

end EpsilonEridani
