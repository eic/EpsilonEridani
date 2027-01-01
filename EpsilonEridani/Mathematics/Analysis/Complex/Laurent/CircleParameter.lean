/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ZPowExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricCircleIntegralExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.BasicExtensions
import EpsilonEridani.Mathematics.Topology.Algebra.FieldExtensions

/-!
# Circle Laurent coefficients of a family of functions

Let `F : E → ℂ → G` be a family of functions depending on a parameter in a normed space. The
statements that assume joint smoothness, `C^m` or `C¹`, are for a real parameter space, smoothness
over `ℝ` and the real derivative in the parameter. Those that assume a jointly continuous parameter
derivative are for a real or complex parameter space and the derivative over the same field. The
circle Laurent coefficients `TauCeti.circleLaurentCoeff (F q) a ρ n` depend only on the values of
`F q` on the circle of radius `|ρ|` about `a`, and the functions need not be holomorphic. If `F` is
jointly `C^m` for `q` in an open set `U` and `z` on the circle, with `m` finite or `∞`, the
coefficients are `C^m` in `q ∈ U`. If `U` is a neighbourhood of `p`, `F` is differentiable in
`q ∈ U` for every `z` on the circle, and `F` and this derivative are jointly continuous in `q ∈ U`
and `z` on the circle, the coefficients are differentiated at `p` under the integral sign.

The radius `ρ` is any real number, as for `TauCeti.circleLaurentCoeff`. For `ρ = 0` all coefficients
vanish.

## Main statements

* `ContDiffOn.parametric_circleLaurentCoeff`: for `U` open and `m` finite or `∞`, the circle Laurent
  coefficients of a `C^m` family are `C^m`.
* `EpsilonEridani.hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv`: for `U` a neighbourhood of
  `p`, the derivative at `p` of a circle Laurent coefficient is the coefficient of the parameter
  derivative.
* `EpsilonEridani.hasFDerivAt_circleLaurentCoeff_of_contDiffOn`: for a real parameter space and a
  family that is jointly `C¹` over `ℝ`, the real derivative at `p` of a circle Laurent coefficient
  is the coefficient of the real parameter derivative.
* `EpsilonEridani.fderiv_circleLaurentCoeff_apply_of_continuousOn_fderiv`: the derivative at
  `p` in one direction is the coefficient of the derivative in that direction.
-/

public section

open Metric Set TauCeti Topology

variable {a : ℂ} {ρ : ℝ}

/-- **Smoothness of the Laurent coefficients in a parameter.** If `(q, z) ↦ F q z` is `C^m` on `U ×
C(a, ρ)` with `U` open and `m` finite or `∞`, then every circle Laurent coefficient of `F q` on that
circle is a `C^m` function of `q ∈ U`. The radius `ρ` is any real number. -/
theorem ContDiffOn.parametric_circleLaurentCoeff {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℂ G] {F : E → ℂ → G} {U : Set E} {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a |ρ|)) (hU : IsOpen U) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ circleLaurentCoeff (F q) a ρ n) U := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simpa only [circleLaurentCoeff_radius_zero] using contDiffOn_const
  simp only [circleLaurentCoeff_def]
  exact (ContDiffOn.parametric_circleIntegral hU (hF.sub_zpow_smul
    (.inl fun x hx ↦ ne_of_mem_sphere hx.2 (abs_ne_zero.2 hρ)))).const_smul _

namespace EpsilonEridani

/-- A circle Laurent coefficient is differentiated in a parameter under the integral sign if the
circle integral with every continuous weight is. The Laurent kernel is such a weight for `ρ ≠ 0`. -/
private theorem hasFDerivAt_circleLaurentCoeff_of_forall_circleIntegral {𝕜 E G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace 𝕜 G] [SMulCommClass 𝕜 ℂ G] {F : E → ℂ → G} {F' : ℂ → E →L[𝕜] G} {p : E}
    (h : ∀ g : ℂ → ℂ, ContinuousOn g (sphere a |ρ|) →
      HasFDerivAt (fun q ↦ ∮ z in C(a, ρ), g z • F q z) (∮ z in C(a, ρ), g z • F' z) p) (n : ℤ) :
    HasFDerivAt (fun q ↦ circleLaurentCoeff (F q) a ρ n) (circleLaurentCoeff F' a ρ n) p := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simpa only [circleLaurentCoeff_radius_zero] using hasFDerivAt_const (0 : G) p
  simp only [circleLaurentCoeff_def]
  exact (h _ (continuousOn_sub_zpow₀ (.inl fun ha ↦
    ne_of_mem_sphere ha (abs_ne_zero.2 hρ) rfl))).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- **Differentiation of a Laurent coefficient in a parameter.** Let `U` be a neighbourhood of `p`
and `ρ` a real number. Suppose that `(q, z) ↦ F q z` is continuous on `U × C(a, ρ)`, and that `q ↦ F
q z` is differentiable on `U` for every `z` on the circle, with a derivative that is continuous on
`U × C(a, ρ)`. Then the derivative at `p` of a circle Laurent coefficient of `F q` is the circle
Laurent coefficient of the derivative of `F` in the parameter. -/
theorem hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv {𝕜 E G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace 𝕜 G] [SMulCommClass 𝕜 ℂ G] {F : E → ℂ → G} {U : Set E} {p : E}
    (hU : U ∈ 𝓝 p)
    (hF : ContinuousOn F.uncurry (U ×ˢ sphere a |ρ|))
    (hd : ∀ z ∈ sphere a |ρ|, DifferentiableOn 𝕜 (fun q ↦ F q z) U)
    (hF' : ContinuousOn (fun x : E × ℂ ↦ fderiv 𝕜 (fun q ↦ F q x.2) x.1) (U ×ˢ sphere a |ρ|))
    (n : ℤ) :
    HasFDerivAt (fun q ↦ circleLaurentCoeff (F q) a ρ n)
      (circleLaurentCoeff (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p) a ρ n) p :=
  hasFDerivAt_circleLaurentCoeff_of_forall_circleIntegral (fun _ hg ↦
    hasFDerivAt_circleIntegral_smul_of_continuousOn_fderiv hU hg hF hd hF') n

/-- **Differentiation of a Laurent coefficient in a parameter, for a `C¹` family.** Let `U` be a
neighbourhood of `p` and `ρ` a real number. If `(q, z) ↦ F q z` is `C¹` over `ℝ` on `U × C(a, ρ)`,
then the real derivative at `p` of a circle Laurent coefficient of `F q` is the circle Laurent
coefficient of the real derivative of `F` in the parameter. -/
theorem hasFDerivAt_circleLaurentCoeff_of_contDiffOn {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℂ G] {F : E → ℂ → G} {U : Set E} {p : E}
    (hU : U ∈ 𝓝 p) (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|)) (n : ℤ) :
    HasFDerivAt (fun q ↦ circleLaurentCoeff (F q) a ρ n)
      (circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n) p :=
  hasFDerivAt_circleLaurentCoeff_of_forall_circleIntegral (fun _ hg ↦
    hasFDerivAt_circleIntegral_smul_of_contDiffOn hU hg hF) n

/-- Under the hypotheses of `hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv`, the derivative
at `p` in the direction `v` of a circle Laurent coefficient of `F q` is the circle Laurent
coefficient of the derivative of `F` in the direction `v`. -/
theorem fderiv_circleLaurentCoeff_apply_of_continuousOn_fderiv {𝕜 E G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace 𝕜 G] [SMulCommClass 𝕜 ℂ G] {F : E → ℂ → G} {U : Set E} {p : E}
    (hU : U ∈ 𝓝 p)
    (hF : ContinuousOn F.uncurry (U ×ˢ sphere a |ρ|))
    (hd : ∀ z ∈ sphere a |ρ|, DifferentiableOn 𝕜 (fun q ↦ F q z) U)
    (hF' : ContinuousOn (fun x : E × ℂ ↦ fderiv 𝕜 (fun q ↦ F q x.2) x.1) (U ×ˢ sphere a |ρ|))
    (n : ℤ) (v : E) :
    fderiv 𝕜 (fun q ↦ circleLaurentCoeff (F q) a ρ n) p v =
      circleLaurentCoeff (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p v) a ρ n := by
  have hcont : ContinuousOn (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p) (sphere a |ρ|) :=
    hF'.fderiv_left_slice (mem_of_mem_nhds hU)
  rw [(hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv hU hF hd hF' n).fderiv,
    ContinuousLinearMap.circleLaurentCoeff_apply hcont.circleIntegrable']

end EpsilonEridani
