/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricCircleIntegralExtensions
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The parameter derivative of a family of holomorphic functions

Let `F : E → ℂ → G` be a family of functions of a complex variable `z`, with values in a complex
Banach space and depending on a parameter `p` in a real or complex normed space. If `F` and its
derivative in `p` are jointly continuous and each `F p` is holomorphic, then the derivative in `p`
is again holomorphic in `z`.

Tau Ceti proves this for a complex variable in any normed space when the family is jointly `C²`
(`TauCeti.differentiableAt_fderiv_slice`), from the symmetry of mixed second derivatives. In one
complex variable Cauchy's integral formula needs only one derivative, in the parameter. For a family
that is jointly `C^k` on the product of an open set `U` of parameters and an open set `D`, and
holomorphic in `z ∈ D` for every `p ∈ U`, one can therefore take `k` parameter derivatives on
`U × D` without losing holomorphy.

## Main statements

* `EpsilonEridani.differentiableOn_fderiv_slice_of_continuousOn_fderiv`: the parameter derivative
  of a family of holomorphic functions with values in a Banach space is holomorphic in the complex
  variable, if the family and its parameter derivative are jointly continuous.
* `EpsilonEridani.differentiableOn_fderiv_slice_of_contDiffOn`: the same for a jointly `C¹` family.
-/

public section

open Complex Metric Set Topology

namespace EpsilonEridani

/-- **Holomorphy of the parameter derivative.** Let `F` be a family of functions with values in a
complex Banach space, `U` a neighbourhood of `p` and `D` an open set. Suppose that `(q, z) ↦ F q z`
is continuous on `U × D`, that `q ↦ F q z` is differentiable on `U` for every `z ∈ D`, with a
derivative that is continuous on `U × D`, and that `F q` is holomorphic on `D` for every `q ∈ U`.
Then the derivative of `F` in the parameter at `p` is holomorphic in `z` on `D`. -/
theorem differentiableOn_fderiv_slice_of_continuousOn_fderiv {𝕜 E G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace 𝕜 G] [SMulCommClass 𝕜 ℂ G] [CompleteSpace G] {F : E → ℂ → G} {U : Set E}
    {D : Set ℂ} {p : E} (hU : U ∈ 𝓝 p) (hD : IsOpen D)
    (hF : ContinuousOn F.uncurry (U ×ˢ D)) (hd : ∀ z ∈ D, DifferentiableOn 𝕜 (fun q ↦ F q z) U)
    (hF' : ContinuousOn (fun x : E × ℂ ↦ fderiv 𝕜 (fun q ↦ F q x.2) x.1) (U ×ˢ D))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) D) :
    DifferentiableOn ℂ (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p) D := by
  intro z₀ hz₀
  obtain ⟨s, hs, hsD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz₀)
  lift s to NNReal using hs.le
  have hsphere : sphere z₀ s ⊆ D := sphere_subset_closedBall.trans hsD
  have hcont : ContinuousOn (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p) (sphere z₀ s) :=
    hF'.comp (by fun_prop : Continuous fun z : ℂ ↦ (p, z)).continuousOn
      fun z hz ↦ ⟨mem_of_mem_nhds hU, hsphere hz⟩
  -- Near `z₀` the parameter derivative is the Cauchy integral of its values on a circle:
  -- differentiate Cauchy's formula for `F q` under the integral sign.
  have hcauchy : ∀ z ∈ ball z₀ (s : ℝ), fderiv 𝕜 (fun q ↦ F q z) p =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(z₀, s), (w - z)⁻¹ • fderiv 𝕜 (fun q ↦ F q w) p := by
    intro z hz
    have hne : ∀ w ∈ sphere z₀ (s : ℝ), w - z ≠ 0 := fun w hw h ↦
      (mem_ball.1 hz).ne (sub_eq_zero.1 h ▸ mem_sphere.1 hw)
    have habs : sphere z₀ |(s : ℝ)| ⊆ D := by rwa [abs_of_pos hs]
    have hker : ContinuousOn (fun w ↦ (w - z)⁻¹) (sphere z₀ |(s : ℝ)|) := by
      rw [abs_of_pos hs]
      exact (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hint := (hasFDerivAt_circleIntegral_smul_of_continuousOn_fderiv hU hker
      (hF.mono (prod_mono_right habs)) (fun w hw ↦ hd w (habs hw))
      (hF'.mono (prod_mono_right habs))).const_smul (2 * Real.pi * I : ℂ)⁻¹
    refine (hint.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hU] with q hq
    exact (((hol q hq).mono hsD).diffContOnCl_ball subset_rfl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
  have hps := hasFPowerSeriesOn_cauchy_integral (hcont.circleIntegrable s.coe_nonneg) hs
  refine (hps.analyticAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds z₀ hs] with z hz using hcauchy z hz

/-- **Holomorphy of the parameter derivative, for a `C¹` family.** Let `F` be a family of functions
with values in a complex Banach space, `U` a neighbourhood of `p` and `D` an open set. If
`(q, z) ↦ F q z` is `C¹` on `U × D` and `F q` is holomorphic on `D` for every `q ∈ U`, then the
derivative of `F` in the parameter at `p` is holomorphic in `z` on `D`. -/
theorem differentiableOn_fderiv_slice_of_contDiffOn {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] {F : E → ℂ → G}
    {U : Set E} {D : Set ℂ} {p : E} (hU : U ∈ 𝓝 p) (hD : IsOpen D)
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ D)) (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) D) :
    DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) D := by
  have hF' := hF.mono (prod_mono_left interior_subset)
  exact differentiableOn_fderiv_slice_of_continuousOn_fderiv (interior_mem_nhds.2 hU) hD
    hF'.continuousOn (fun _ hz ↦ (hF'.uncurry_right hz).differentiableOn_one)
    (ContDiffOn.fderiv_left (n := 0) isOpen_interior
      (by simpa only [zero_add] using hF')).continuousOn fun q hq ↦ hol q (interior_subset hq)

end EpsilonEridani
