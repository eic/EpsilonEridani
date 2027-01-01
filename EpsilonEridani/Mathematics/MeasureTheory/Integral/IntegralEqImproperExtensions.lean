/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Improper integrals

## Exhausting a space by balls

For an integrable function `f` on a pseudometric space, the integrals of `f` over the balls
`ball x R` converge to the integral of `f` over the whole space as `R → ∞`
(`MeasureTheory.tendsto_setIntegral_ball_of_integrable`). This removes a radial cutoff from an
integral, for any centre, measure and Banach-space codomain.

## Integration by parts for a linear differential equation

If `φ' = a φ + S` on the real line, integrating against a weight `g` moves the operator `d/ds - a`
onto the weight: `∫ (g' + g a) φ = -∫ g S`
(`MeasureTheory.integral_deriv_add_mul_mul_eq_neg_integral_mul`).

## Inversion of a half-line

The substitution `y = x⁻¹` turns an integral over `(c, ∞)`, for `c > 0`, into one over the bounded
interval `(0, c⁻¹)` with the Jacobian `(x ^ 2)⁻¹`
(`MeasureTheory.integral_Ioi_eq_integral_Ioo_inv`,
`MeasureTheory.integrableOn_Ioi_iff_integrableOn_Ioo_inv`).
-/

public section

open Filter Metric
open scoped Topology

namespace MeasureTheory

variable {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Removing a radial cutoff.** For an integrable function `f`, the integral over the ball
`ball x R` converges to the integral over the whole space as `R → ∞`. -/
theorem tendsto_setIntegral_ball_of_integrable {f : α → E} (x : α) (hf : Integrable f μ) :
    Tendsto (fun R => ∫ y in ball x R, f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) :=
  (aecover_ball tendsto_id).integral_tendsto_of_countably_generated hf

/-- **Integration by parts for a linear differential equation.** If `φ' = a φ + S` on the real
line, then `∫ (g' + g a) φ = -∫ g S` for every differentiable weight `g` for which the products
are integrable. -/
theorem integral_deriv_add_mul_mul_eq_neg_integral_mul {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {φ S a g g' : ℝ → A}
    (hφ : ∀ s, HasDerivAt φ (a s * φ s + S s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hgφ : Integrable fun s => g s * φ s) (hg'φ : Integrable fun s => g' s * φ s)
    (hgaφ : Integrable fun s => g s * a s * φ s) (hgS : Integrable fun s => g s * S s) :
    ∫ s, (g' s + g s * a s) * φ s = -∫ s, g s * S s := by
  have hsplit (s : ℝ) : g s * (a s * φ s + S s) = g s * a s * φ s + g s * S s := by
    rw [mul_add, mul_assoc]
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable (fun s _ => hg s)
    (fun s _ => hφ s) ((hgaφ.add hgS).congr (.of_forall fun s => (hsplit s).symm)) hg'φ hgφ
  simp only [hsplit] at hparts
  rw [integral_add hgaφ hgS] at hparts
  simp only [add_mul]
  rw [integral_add hg'φ hgaφ, neg_eq_iff_eq_neg.1 hparts.symm]
  abel

private theorem image_inv_Ioo_zero_inv {c : ℝ} (hc : 0 < c) :
    (·⁻¹) '' Set.Ioo 0 c⁻¹ = Set.Ioi c := by
  rw [Set.image_inv_eq_inv, Set.inv_Ioo_0_left (inv_pos.mpr hc), inv_inv]

/-- The substitution `y = x⁻¹` in an integral over `(c, ∞)`, for `c > 0`. -/
theorem integral_Ioi_eq_integral_Ioo_inv {c : ℝ} (hc : 0 < c) (g : ℝ → E) :
    ∫ y in Set.Ioi c, g y = ∫ x in Set.Ioo 0 c⁻¹, (x ^ 2)⁻¹ • g x⁻¹ := by
  rw [← image_inv_Ioo_zero_inv hc, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) inv_injective.injOn]
  simp

/-- The substitution `y = x⁻¹` preserves integrability over `(c, ∞)`, for `c > 0`. -/
theorem integrableOn_Ioi_iff_integrableOn_Ioo_inv {c : ℝ} (hc : 0 < c) (g : ℝ → E) :
    IntegrableOn g (Set.Ioi c) ↔
      IntegrableOn (fun x => (x ^ 2)⁻¹ • g x⁻¹) (Set.Ioo 0 c⁻¹) := by
  rw [← image_inv_Ioo_zero_inv hc, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
    inv_injective.injOn]
  simp

end MeasureTheory
