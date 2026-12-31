/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricCircleIntegralExtensions
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The parameter derivative of a continuously differentiable family of holomorphic functions

Let `F : E → ℂ → G` be a family of functions of a complex variable `z`, depending on a parameter
`p` in a real normed space. If `F` is jointly `C¹` and each `F p` is holomorphic, then the
derivative in `p` is again holomorphic in `z`.

Tau Ceti proves this for a complex variable in any normed space when the family is jointly `C²`
(`TauCeti.differentiableAt_fderiv_slice`), from the symmetry of mixed second derivatives. In one
complex variable Cauchy's integral formula needs only `C¹`, so that `k` parameter derivatives can be
taken of a `C^k` family without losing holomorphy.

## Main statement

* `ContDiffOn.differentiableOn_fderiv_slice`: the parameter derivative of a jointly `C¹` family of
  holomorphic functions is holomorphic.
-/

public section

open Complex Metric Set Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G] [CompleteSpace G] {F : E → ℂ → G} {U : Set E} {D : Set ℂ}

/-- **Holomorphy of the parameter derivative.** If `(q, z) ↦ F q z` is `C¹` on
`U × D` for a neighbourhood `U` of `p` and an open set `D`, and `F q` is holomorphic on `D` for
every `q ∈ U`, then the derivative of `F` in the parameter at `p` is holomorphic in `z` on `D`. -/
theorem ContDiffOn.differentiableOn_fderiv_slice (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ D))
    {p : E} (hU : U ∈ 𝓝 p) (hD : IsOpen D) (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) D) :
    DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) D := by
  intro z₀ hz₀
  obtain ⟨s, hs, hsD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz₀)
  lift s to NNReal using hs.le
  have hsphere : sphere z₀ s ⊆ D := sphere_subset_closedBall.trans hsD
  have hcont : ContinuousOn (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) (sphere z₀ s) :=
    (hF.continuousOn_fderiv_uncurry_right hU).mono hsphere
  -- Near `z₀` the parameter derivative is the Cauchy integral of its values on a circle:
  -- differentiate Cauchy's formula for `F q` under the integral sign.
  have hcauchy : ∀ z ∈ ball z₀ (s : ℝ), fderiv ℝ (fun q ↦ F q z) p =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(z₀, s), (w - z)⁻¹ • fderiv ℝ (fun q ↦ F q w) p := by
    intro z hz
    have hne : ∀ w ∈ sphere z₀ (s : ℝ), w - z ≠ 0 := fun w hw h ↦
      (mem_ball.1 hz).ne (sub_eq_zero.1 h ▸ mem_sphere.1 hw)
    have hker : ContinuousOn (fun w ↦ (w - z)⁻¹) (sphere z₀ |(s : ℝ)|) := by
      rw [abs_of_pos hs]
      exact (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hint := (hasFDerivAt_circleIntegral_smul_of_contDiffOn hU hker
      (hF.mono (prod_mono_right (by rwa [abs_of_pos hs])))).const_smul (2 * Real.pi * I : ℂ)⁻¹
    refine (hint.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hU] with q hq
    exact (((hol q hq).mono hsD).diffContOnCl_ball subset_rfl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
  have hps := hasFPowerSeriesOn_cauchy_integral (hcont.circleIntegrable s.coe_nonneg) hs
  refine (hps.analyticAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds z₀ hs] with z hz using hcauchy z hz
