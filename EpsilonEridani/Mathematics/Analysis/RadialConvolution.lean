/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection

/-!
# Convolution of radially decreasing functions

The convolution of two real-valued functions that decrease with distance from the origin also
decreases with distance, wherever the convolution exists. This gives radial monotonicity of
overlap kernels formed by integrating the product of two displaced radial profiles. In
particular, the overlap of two radially decreasing nuclear thickness functions decreases
with the impact parameter.
-/

public section

open MeasureTheory TauCeti
open scoped Convolution InnerProductSpace

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Convolution of radially decreasing functions is radially decreasing, at points where the
convolution exists. The functions may take signed values. -/
theorem convolution_mul_le_of_norm_le {f g : E → ℝ}
    (hf : ∀ ⦃u v : E⦄, ‖u‖ ≤ ‖v‖ → f v ≤ f u)
    (hg : ∀ ⦃u v : E⦄, ‖u‖ ≤ ‖v‖ → g v ≤ g u)
    {x y : E} (hxy : ‖x‖ ≤ ‖y‖)
    (hx : ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) μ)
    (hy : ConvolutionExistsAt f g y (ContinuousLinearMap.mul ℝ ℝ) μ) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) y ≤
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  -- The geometric comparison and measure preservation use TauCeti's hyperplane reflection lemmas.
  -- The perpendicular bisector of `x` and `y` has normal `x - y`. Its closed half-space
  -- containing `x` also contains the origin, because `‖x‖ ≤ ‖y‖`.
  let ν := x - y
  let c := (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2
  let r := hyperplaneReflection ν c
  have hν : ν ≠ 0 := sub_ne_zero.mpr hne
  have hc : c ≤ 0 := by
    dsimp [c]
    nlinarith [sq_le_sq₀ (norm_nonneg x) (norm_nonneg y) |>.mpr hxy]
  have hheight : ⟪x, ν⟫_ℝ - c = ‖ν‖ ^ 2 / 2 := by
    dsimp [ν, c]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  have hrxy : r x = y := by
    dsimp only [r]
    rw [hyperplaneReflection_apply, hheight]
    have hfactor : 2 * (‖ν‖ ^ 2 / 2 / ‖ν‖ ^ 2) = 1 := by
      field_simp [norm_ne_zero_iff.mpr hν]
    rw [hfactor, one_smul]
    simp [ν]
  have hrr (t : E) : r (r t) = t := hyperplaneReflection_hyperplaneReflection ν c t
  have hryx : r y = x := by rw [← hrxy, hrr]
  have hg_reflect (a b t : E) (hab : r a = b) : g (a - r t) = g (b - t) := by
    have heq := r.dist_map a (r t)
    rw [hab, hrr, dist_eq_norm, dist_eq_norm] at heq
    exact le_antisymm (hg heq.le) (hg heq.ge)
  -- Pair the two integrands at each point and its mirror image.
  let D := fun t : E ↦ f t * g (x - t) - f t * g (y - t)
  have hD (t : E) (ht : c ≤ ⟪t, ν⟫_ℝ) : 0 ≤ D t + D (r t) := by
    have h0 : c ≤ ⟪(0 : E), ν⟫_ℝ := by simpa using hc
    have hxt : c ≤ ⟪x, ν⟫_ℝ := by nlinarith [sq_nonneg ‖ν‖]
    have hnorm := dist_le_dist_hyperplaneReflection h0 ht
    have hf' : f (r t) ≤ f t := hf (by simpa [r] using hnorm)
    have hdist := dist_le_dist_hyperplaneReflection hxt ht
    have hswap := r.dist_map x (r t)
    rw [hrxy, hrr] at hswap
    rw [← hswap, dist_eq_norm, dist_eq_norm] at hdist
    have hg' := hg hdist
    dsimp only [D]
    rw [hg_reflect x y t hrxy, hg_reflect y x t hryx]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr hg')]
  have hD_all (t : E) : 0 ≤ D t + D (r t) := by
    rcases le_or_gt c ⟪t, ν⟫_ℝ with ht | ht
    · exact hD t ht
    · have hrt : c ≤ ⟪r t, ν⟫_ℝ := by
        dsimp only [r]
        rw [inner_hyperplaneReflection hν]
        linarith
      simpa [hrr, add_comm] using hD (r t) hrt
  -- Reflection preserves Haar measure, so the integral of the paired difference is twice
  -- the difference of the two convolutions.
  have hμ := measurePreserving_hyperplaneReflection μ ν c
  have hDx : Integrable (fun t ↦ f t * g (x - t)) μ := hx.integrable
  have hDy : Integrable (fun t ↦ f t * g (y - t)) μ := hy.integrable
  have hDi : Integrable D μ := hDx.sub hDy
  have hcomp : Integrable (fun t ↦ D (r t)) μ := hμ.integrable_comp_of_integrable hDi
  have hpair := integral_nonneg (μ := μ) (f := fun t ↦ D t + D (r t)) hD_all
  rw [integral_add hDi hcomp, hμ.integral_comp r.toHomeomorph.measurableEmbedding D,
    integral_sub hDx hDy] at hpair
  rw [convolution_mul, convolution_mul]
  linarith

end EpsilonEridani
