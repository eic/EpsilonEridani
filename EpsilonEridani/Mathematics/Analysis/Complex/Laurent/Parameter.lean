/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Meromorphic.Germ
public import EpsilonEridani.Mathematics.RingTheory.LaurentSeries.PolePart
public import TauCeti.Analysis.Complex.Laurent.MeromorphicGerm
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.BasicExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.CircleParameter
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.MeromorphicGerm
import EpsilonEridani.Mathematics.Analysis.Complex.Parameter.Deriv
import EpsilonEridani.Mathematics.Topology.MetricSpace.EBallExtensions
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Laurent coefficients of a family of meromorphic functions

Let `F : E → ℂ → ℂ` be a family of functions depending on a parameter in a real normed space, with
`F q` meromorphic at `a` for `q ∈ U`. Suppose that `F` is jointly smooth for `q ∈ U` and `z` in a
punctured disc of radius `r > 0` about `a`, and holomorphic in `z` there. One circle in the
punctured disc computes the coefficients of the Laurent expansions at `a` of all the germs
`meromorphicGermOf (F q) a`. The results on circle Laurent coefficients of
`EpsilonEridani.Mathematics.Analysis.Complex.Laurent.CircleParameter` therefore carry over to the
coefficients of the Laurent expansion, of its pole part and of the principal part.

No common bound on the orders of the poles is needed for a single coefficient. Without such a bound
it is a separate hypothesis that the derivative of the family in a direction `v` is meromorphic at
`a`. It is needed to identify the derivatives of the coefficients with the coefficients of a
meromorphic germ, that of the derivative of the family. The coefficients are differentiable without
it.

## Main statements

* `ContDiffOn.parametric_coeff_laurentSeries`, `ContDiffOn.parametric_coeff_polePart` and
  `ContDiffOn.parametric_coeff_principalPart`: for `U` open, the coefficients of the Laurent
  expansion, of its pole part and of the principal part of the germs are `C^m`.
* `ContDiffOn.hasFDerivAt_coeff_laurentSeries`: for `U` a neighbourhood of `p`, the derivative at
  `p` of a Laurent coefficient is the circle Laurent coefficient of the parameter derivative.
* `ContDiffOn.differentiableAt_coeff_principalPart`: for `U` a neighbourhood of `p`, the
  coefficients of the principal part of the germs are differentiable at `p`.
* `ContDiffOn.fderiv_coeff_laurentSeries_apply`, `ContDiffOn.fderiv_coeff_polePart_apply` and
  `ContDiffOn.fderiv_coeff_principalPart_apply`: for `U` a neighbourhood of `p`, and if the
  derivative of the family at `p` in the direction `v` is meromorphic at `a`, the derivatives of the
  coefficients at `p` in the direction `v` are the coefficients for the germ of that derivative.
-/

public section

open Filter Metric Set TauCeti Topology EpsilonEridani
open TauCeti.meromorphicGerms (laurentSeries principalPart)
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ → ℂ} {U : Set E} {a : ℂ}
  {r : ℝ≥0∞} {p : E}

/-- Let `U` be open and `r > 0`. If `F` is jointly `C^m` for `q ∈ U` and `z` in the punctured disc
of radius `r` about `a`, holomorphic in `z` there, and meromorphic at `a` for every `q ∈ U`, then
the Laurent coefficients of `F q` at `a` are `C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_laurentSeries {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : IsOpen U) (hr : 0 < r) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ (laurentSeries a (meromorphicGermOf (F q) a)).coeff n) U := by
  obtain ⟨ρ, hρ, hρr, hsphere⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  rw [← abs_of_pos hρ] at hsphere
  exact ((hF.mono (prod_mono_right hsphere)).parametric_circleLaurentCoeff hU n).congr fun q hq ↦
    coeff_laurentSeries_eq_circleLaurentCoeff (coe_meromorphicGermOf (hmer q hq)) (hol q hq) hρ
      hρr n

/-- **Differentiation of the Laurent coefficients in a parameter.** Let `U` be a neighbourhood of
`p` and `0 < ρ < r`. If `F` is jointly `C¹` for `q ∈ U` and `z` in the punctured disc of radius `r`
about `a`, holomorphic in `z` there, and meromorphic at `a` for every `q ∈ U`, then the derivative
at `p` of the `n`-th Laurent coefficient of `F q` at `a` is the circle Laurent coefficient, on the
circle of radius `ρ`, of the derivative of `F` in the parameter. -/
theorem ContDiffOn.hasFDerivAt_coeff_laurentSeries {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    HasFDerivAt (fun q ↦ (laurentSeries a (meromorphicGermOf (F q) a)).coeff n)
      (circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n) p := by
  have hsphere : sphere a |ρ| ⊆ eball a r \ {a} := by
    simpa only [closedBall_zero, abs_of_pos hρ] using
      sphere_subset_eball_sdiff_closedBall (c := a) hρ hρr
  have hF1 := hF.mono (prod_mono interior_subset hsphere)
  refine (hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv (interior_mem_nhds.2 hU)
    hF1.continuousOn (fun z hz ↦ (hF1.uncurry_right hz).differentiableOn_one)
    (ContDiffOn.fderiv_left (n := 0) isOpen_interior
      (by simpa only [zero_add] using hF1)).continuousOn n).congr_of_eventuallyEq ?_
  filter_upwards [hU] with q hq
  exact coeff_laurentSeries_eq_circleLaurentCoeff (coe_meromorphicGermOf (hmer q hq)) (hol q hq) hρ
    hρr n

/-- **Laurent coefficients commute with differentiation in a parameter.** Let `U` be a neighbourhood
of `p` and `r > 0`. Suppose that `F` is jointly `C¹` for `q ∈ U` and `z` in the punctured disc of
radius `r` about `a`, holomorphic in `z` there, and meromorphic at `a` for every `q ∈ U`. If the
derivative of `F` at `p` in the direction `v` is meromorphic at `a`, then its `n`-th Laurent
coefficient is the derivative at `p` in the direction `v` of the `n`-th Laurent coefficient of
`F q`. -/
theorem ContDiffOn.fderiv_coeff_laurentSeries_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hr : 0 < r) {v : E}
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (n : ℤ) :
    fderiv ℝ (fun q ↦ (laurentSeries a (meromorphicGermOf (F q) a)).coeff n) p v =
      (laurentSeries a (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a)).coeff n := by
  obtain ⟨ρ, hρ, hρr, hsphere⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  have hF1 := hF.mono (prod_mono_left interior_subset)
  have hderiv := differentiableOn_fderiv_slice_of_continuousOn_fderiv (interior_mem_nhds.2 hU)
    (isOpen_eball.sdiff isClosed_singleton) hF1.continuousOn
    (fun z hz ↦ (hF1.uncurry_right hz).differentiableOn_one)
    (ContDiffOn.fderiv_left (n := 0) isOpen_interior
      (by simpa only [zero_add] using hF1)).continuousOn fun q hq ↦ hol q (interior_subset hq)
  rw [(hF.hasFDerivAt_coeff_laurentSeries hol hmer hU hρ hρr n).fderiv,
    ContinuousLinearMap.circleLaurentCoeff_apply
      ((hderiv.continuousOn.mono hsphere).circleIntegrable hρ.le),
    coeff_laurentSeries_eq_circleLaurentCoeff (coe_meromorphicGermOf hv)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp_differentiableOn_of_map_smul
        (fun c L ↦ smul_apply L c v) hderiv) hρ hρr]

/-- Under the hypotheses of `ContDiffOn.parametric_coeff_laurentSeries` (`U` open, `r > 0`), the
coefficients of the pole part of the Laurent expansion of `F q` at `a` are `C^m` functions of
`q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_polePart {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : IsOpen U) (hr : 0 < r) (n : ℤ) :
    ContDiffOn ℝ m
      (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n)
      U := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.parametric_coeff_laurentSeries hol hmer hU hr n
  · exact contDiffOn_const

/-- Under the hypotheses of `ContDiffOn.fderiv_coeff_laurentSeries_apply` (`U` a neighbourhood of
`p`, `r > 0`, and the derivative of `F` at `p` in the direction `v` meromorphic at `a`), the
derivative at `p` in the direction `v` of a coefficient of the pole part of the Laurent expansion of
`F q` is the coefficient of the pole part of the expansion of the derivative of `F`. -/
theorem ContDiffOn.fderiv_coeff_polePart_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hr : 0 < r) {v : E}
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (n : ℤ) :
    fderiv ℝ
        (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n)
        p v =
      (LaurentSeries.polePart ℂ (laurentSeries a
        (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a))).coeff n := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.fderiv_coeff_laurentSeries_apply hol hmer hU hr hv n
  · simp

/-- Under the hypotheses of `ContDiffOn.parametric_coeff_laurentSeries` (`U` open, `r > 0`), the
coefficients of the principal part of `F q` at `a` are `C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_principalPart {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : IsOpen U) (hr : 0 < r) (i : ℕ) :
    ContDiffOn ℝ m (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i) U := by
  rcases eq_or_ne i 0 with rfl | hi
  · simpa only [meromorphicGerms.coeff_zero_principalPart] using contDiffOn_const
  · simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
      hF.parametric_coeff_laurentSeries hol hmer hU hr _

/-- Let `U` be a neighbourhood of `p` and `r > 0`. If `F` is jointly `C¹` for `q ∈ U` and `z` in the
punctured disc of radius `r` about `a`, holomorphic in `z` there, and meromorphic at `a` for every
`q ∈ U`, then the coefficients of the principal part of `F q` at `a` are differentiable at `p`. -/
theorem ContDiffOn.differentiableAt_coeff_principalPart
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hr : 0 < r) (i : ℕ) :
    DifferentiableAt ℝ (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i) p := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [meromorphicGerms.coeff_zero_principalPart, differentiableAt_const]
  · obtain ⟨ρ, hρ, hρr, -⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
    simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
      (hF.hasFDerivAt_coeff_laurentSeries hol hmer hU hρ hρr _).differentiableAt

/-- Under the hypotheses of `ContDiffOn.fderiv_coeff_laurentSeries_apply` (`U` a neighbourhood of
`p`, `r > 0`, and the derivative of `F` at `p` in the direction `v` meromorphic at `a`), the
derivative at `p` in the direction `v` of a coefficient of the principal part of `F q` is the
coefficient of the principal part of the derivative of `F`. -/
theorem ContDiffOn.fderiv_coeff_principalPart_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hr : 0 < r) {v : E}
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (i : ℕ) :
    fderiv ℝ (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i) p v =
      (principalPart (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a)).coeff i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [meromorphicGerms.coeff_zero_principalPart]
  · simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
      hF.fderiv_coeff_laurentSeries_apply hol hmer hU hr hv _
