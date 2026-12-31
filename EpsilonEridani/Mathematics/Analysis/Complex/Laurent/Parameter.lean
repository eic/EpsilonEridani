/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.RingTheory.LaurentSeries.PolePart
public import TauCeti.Analysis.Complex.Laurent.MeromorphicGerm
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricCircleIntegralExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.BasicExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.MeromorphicGerm
import EpsilonEridani.Mathematics.Analysis.Complex.Parameter.Deriv
import EpsilonEridani.Mathematics.Topology.MetricSpace.EBallExtensions
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Laurent coefficients of a family of functions

Let `F : E → ℂ → G` be a family of functions depending on a parameter in a normed space, real for
the statements on smoothness, and real or complex for those on the derivative of a coefficient on a
circle.

**Coefficients on a circle.** Let `ρ > 0`. The circle Laurent coefficients
`TauCeti.circleLaurentCoeff (F q) a ρ n` depend only on the values of `F q` on the circle of radius
`ρ` about `a`, and the functions need not be holomorphic. If `F` is jointly `C^m` for `q` in an open
set `U` and `z` on the circle, the coefficients are `C^m` in `q ∈ U`. If `U` is a neighbourhood of
`p`, `F` is differentiable in `q ∈ U` for every `z` on the circle, and `F` and this derivative are
jointly continuous in `q ∈ U` and `z` on the circle, the coefficients are differentiated at `p`
under the integral sign.

**Coefficients of germs.** Let `G = ℂ`, and let `F q` represent a meromorphic germ `φ q` at `a` for
`q ∈ U`. Suppose that `F` is jointly smooth for `q ∈ U` and `z` in a punctured disc of radius
`r > 0` about `a`, and holomorphic in `z` there. One circle in the punctured disc computes the
coefficients of all the Laurent expansions, so the statements carry over to them, and to the
coefficients of the pole part and of the principal part. No common bound on the orders of the poles
is needed for a single coefficient.

## Main statements

* `ContDiffOn.parametric_circleLaurentCoeff`: for `U` open, the circle Laurent coefficients of a
  `C^m` family are `C^m`.
* `EpsilonEridani.hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv`: for `U` a neighbourhood of
  `p`, the derivative at `p` of a circle Laurent coefficient is the coefficient of the parameter
  derivative. `EpsilonEridani.fderiv_circleLaurentCoeff_apply_of_continuousOn_fderiv` is the same
  for the derivative in one direction.
* `ContDiffOn.parametric_coeff_laurentSeries`, `ContDiffOn.parametric_coeff_polePart` and
  `ContDiffOn.parametric_coeff_principalPart`: for `U` open, the coefficients of the Laurent
  expansion, of its pole part and of the principal part of the germs are `C^m`.
* `ContDiffOn.fderiv_coeff_laurentSeries_apply`, `ContDiffOn.fderiv_coeff_polePart_apply` and
  `ContDiffOn.fderiv_coeff_principalPart_apply`: for `U` a neighbourhood of `p`, their derivatives
  at `p` in a direction `v` are the coefficients for the germ of the derivative of the family in the
  direction `v`.
-/

public section

open Filter Metric Set TauCeti Topology
open TauCeti.meromorphicGerms (laurentSeries principalPart)
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {a : ℂ} {ρ : ℝ} {p : E}

/-! ### Coefficients on a circle -/

section Circle

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {F : E → ℂ → G}

/-- **Smoothness of the Laurent coefficients in a parameter.** If `(q, z) ↦ F q z` is `C^m` on
`U × C(a, ρ)` with `U` open and `ρ > 0`, then every circle Laurent coefficient of `F q` on that
circle is a `C^m` function of `q ∈ U`. -/
theorem ContDiffOn.parametric_circleLaurentCoeff {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a ρ)) (hU : IsOpen U) (hρ : 0 < ρ) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ circleLaurentCoeff (F q) a ρ n) U := by
  simp only [circleLaurentCoeff_def]
  refine (ContDiffOn.parametric_circleIntegral hU ?_).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  rw [abs_of_pos hρ]
  exact hF.sub_zpow_smul (fun x hx ↦ ne_of_mem_sphere hx.2 hρ.ne') _

namespace EpsilonEridani

/-- **Differentiation of a Laurent coefficient in a parameter.** Let `U` be a neighbourhood of `p`
and `ρ > 0`. Suppose that `(q, z) ↦ F q z` is continuous on `U × C(a, ρ)`, and that `q ↦ F q z` is
differentiable on `U` for every `z` on the circle, with a derivative that is continuous on
`U × C(a, ρ)`. Then the derivative at `p` of a circle Laurent coefficient of `F q` is the circle
Laurent coefficient of the derivative of `F` in the parameter. -/
theorem hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv {𝕜 E G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace 𝕜 G] [SMulCommClass 𝕜 ℂ G] {F : E → ℂ → G} {U : Set E} {p : E}
    (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hF : ContinuousOn F.uncurry (U ×ˢ sphere a ρ))
    (hd : ∀ z ∈ sphere a ρ, DifferentiableOn 𝕜 (fun q ↦ F q z) U)
    (hF' : ContinuousOn (fun x : E × ℂ ↦ fderiv 𝕜 (fun q ↦ F q x.2) x.1) (U ×ˢ sphere a ρ))
    (n : ℤ) :
    HasFDerivAt (fun q ↦ circleLaurentCoeff (F q) a ρ n)
      (circleLaurentCoeff (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p) a ρ n) p := by
  have hker : ContinuousOn (fun z ↦ (z - a) ^ (-n - 1)) (sphere a ρ) :=
    (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz ↦
      .inl (sub_ne_zero.2 (ne_of_mem_sphere hz hρ.ne'))
  rw [← abs_of_pos hρ] at hF hd hF' hker
  simp only [circleLaurentCoeff_def]
  exact (hasFDerivAt_circleIntegral_smul_of_continuousOn_fderiv hU hker hF hd hF').const_smul
    (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- Under the hypotheses of `hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv`, the derivative
at `p` in the direction `v` of a circle Laurent coefficient of `F q` is the circle Laurent
coefficient of the derivative of `F` in the direction `v`. -/
theorem fderiv_circleLaurentCoeff_apply_of_continuousOn_fderiv {𝕜 E G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace 𝕜 G] [SMulCommClass 𝕜 ℂ G] {F : E → ℂ → G} {U : Set E} {p : E}
    (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hF : ContinuousOn F.uncurry (U ×ˢ sphere a ρ))
    (hd : ∀ z ∈ sphere a ρ, DifferentiableOn 𝕜 (fun q ↦ F q z) U)
    (hF' : ContinuousOn (fun x : E × ℂ ↦ fderiv 𝕜 (fun q ↦ F q x.2) x.1) (U ×ˢ sphere a ρ))
    (n : ℤ) (v : E) :
    fderiv 𝕜 (fun q ↦ circleLaurentCoeff (F q) a ρ n) p v =
      circleLaurentCoeff (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p v) a ρ n := by
  have hcont : ContinuousOn (fun z ↦ fderiv 𝕜 (fun q ↦ F q z) p) (sphere a ρ) :=
    hF'.comp (by fun_prop : Continuous fun z : ℂ ↦ (p, z)).continuousOn
      fun z hz ↦ ⟨mem_of_mem_nhds hU, hz⟩
  rw [(hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv hU hρ hF hd hF' n).fderiv,
    ContinuousLinearMap.circleLaurentCoeff_apply (hcont.circleIntegrable hρ.le)]

end EpsilonEridani

end Circle

/-! ### Coefficients of germs -/

section Germ

open EpsilonEridani

variable {F : E → ℂ → ℂ} {r : ℝ≥0∞} {φ : E → meromorphicGerms ℂ a} {ψ : meromorphicGerms ℂ a}

/-- Let `U` be open and `r > 0`, and let `F q` represent the germ `φ q` for `q ∈ U`. If `F` is
jointly `C^m` for `q ∈ U` and `z` in the punctured disc of radius `r` about `a`, and holomorphic in
`z` there, then the Laurent coefficients of `φ q` are `C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_laurentSeries {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a})) (hU : IsOpen U) (hr : 0 < r)
    (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ (laurentSeries a (φ q)).coeff n) U := by
  obtain ⟨ρ, hρ, hρr, hsphere⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  exact ((hF.mono (prod_mono_right hsphere)).parametric_circleLaurentCoeff hU hρ n).congr
    fun q hq ↦ coeff_laurentSeries_eq_circleLaurentCoeff (hφ q hq) (hol q hq) hρ hρr n

/-- **Laurent coefficients commute with differentiation in a parameter.** Let `U` be a neighbourhood
of `p` and `r > 0`, and let `F q` represent the germ `φ q` for `q ∈ U`. Suppose that `F` is jointly
`C¹` for `q ∈ U` and `z` in the punctured disc of radius `r` about `a`, and holomorphic in `z`
there. If the germ `ψ` is represented by the derivative of `F` at `p` in the direction `v`, then the
derivative at `p` in the direction `v` of the `n`-th Laurent coefficient of `φ q` is the `n`-th
Laurent coefficient of `ψ`. -/
theorem ContDiffOn.fderiv_coeff_laurentSeries_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a})) (hU : U ∈ 𝓝 p) (hr : 0 < r)
    (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) {v : E}
    (hψ : (ψ : Germ (𝓝[≠] a) ℂ) = fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (n : ℤ) :
    fderiv ℝ (fun q ↦ (laurentSeries a (φ q)).coeff n) p v = (laurentSeries a ψ).coeff n := by
  obtain ⟨ρ, hρ, hρr, hsphere⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  -- The hypotheses of differentiation under the integral sign, on the interior of `U`.
  have hV : interior U ∈ 𝓝 p := interior_mem_nhds.2 hU
  have hF1 := hF.mono (prod_mono_left interior_subset)
  have hd (z : ℂ) (hz : z ∈ eball a r \ {a}) := hF1.differentiableOn_uncurry_right hz
  have hF' := hF1.continuousOn_fderiv_uncurry isOpen_interior
  have hderiv : DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (eball a r \ {a}) :=
    (ContinuousLinearMap.apply ℝ ℂ v).comp_differentiableOn_of_map_smul
      (fun c L ↦ smul_apply L c v)
      (differentiableOn_fderiv_of_continuousOn_fderiv hV (isOpen_eball.sdiff isClosed_singleton)
        hF1.continuousOn hd hF' fun q hq ↦ hol q (interior_subset hq))
  have hcoeff : (fun q ↦ (laurentSeries a (φ q)).coeff n) =ᶠ[𝓝 p]
      fun q ↦ circleLaurentCoeff (F q) a ρ n := by
    filter_upwards [hU] with q hq
    exact coeff_laurentSeries_eq_circleLaurentCoeff (hφ q hq) (hol q hq) hρ hρr n
  rw [hcoeff.fderiv_eq, fderiv_circleLaurentCoeff_apply_of_continuousOn_fderiv hV hρ
      (hF1.continuousOn.mono (prod_mono_right hsphere)) (fun z hz ↦ hd z (hsphere hz))
      (hF'.mono (prod_mono_right hsphere)),
    coeff_laurentSeries_eq_circleLaurentCoeff hψ hderiv hρ hρr]

/-- Under the hypotheses of `ContDiffOn.parametric_coeff_laurentSeries` (`U` open, `r > 0`), the
coefficients of the pole part of the Laurent expansion of `φ q` are `C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_polePart {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a})) (hU : IsOpen U) (hr : 0 < r)
    (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (φ q))).coeff n) U := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.parametric_coeff_laurentSeries hol hU hr hφ n
  · exact contDiffOn_const

/-- Under the hypotheses of `ContDiffOn.fderiv_coeff_laurentSeries_apply` (`U` a neighbourhood of
`p`, `r > 0`, and `ψ` represented by the derivative of `F` at `p` in the direction `v`), the
derivative at `p` in the direction `v` of a coefficient of the pole part of the Laurent expansion of
`φ q` is the coefficient of the pole part of the expansion of `ψ`. -/
theorem ContDiffOn.fderiv_coeff_polePart_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a})) (hU : U ∈ 𝓝 p) (hr : 0 < r)
    (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) {v : E}
    (hψ : (ψ : Germ (𝓝[≠] a) ℂ) = fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (n : ℤ) :
    fderiv ℝ (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (φ q))).coeff n) p v =
      (LaurentSeries.polePart ℂ (laurentSeries a ψ)).coeff n := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.fderiv_coeff_laurentSeries_apply hol hU hr hφ hψ n
  · simp

/-- Under the hypotheses of `ContDiffOn.parametric_coeff_laurentSeries` (`U` open, `r > 0`), the
coefficients of the principal part of `φ q` are `C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_principalPart {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a})) (hU : IsOpen U) (hr : 0 < r)
    (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (i : ℕ) :
    ContDiffOn ℝ m (fun q ↦ (principalPart (φ q)).coeff i) U := by
  rcases eq_or_ne i 0 with rfl | hi
  · simpa only [meromorphicGerms.coeff_zero_principalPart] using contDiffOn_const
  · simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
      hF.parametric_coeff_laurentSeries hol hU hr hφ _

/-- Under the hypotheses of `ContDiffOn.fderiv_coeff_laurentSeries_apply` (`U` a neighbourhood of
`p`, `r > 0`, and `ψ` represented by the derivative of `F` at `p` in the direction `v`), the
derivative at `p` in the direction `v` of a coefficient of the principal part of `φ q` is the
coefficient of the principal part of `ψ`. -/
theorem ContDiffOn.fderiv_coeff_principalPart_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a})) (hU : U ∈ 𝓝 p) (hr : 0 < r)
    (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) {v : E}
    (hψ : (ψ : Germ (𝓝[≠] a) ℂ) = fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (i : ℕ) :
    fderiv ℝ (fun q ↦ (principalPart (φ q)).coeff i) p v = (principalPart ψ).coeff i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [meromorphicGerms.coeff_zero_principalPart]
  · simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
      hF.fderiv_coeff_laurentSeries_apply hol hU hr hφ hψ _

end Germ
