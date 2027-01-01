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
import EpsilonEridani.Mathematics.Analysis.Meromorphic.LaurentSeries

/-!
# Laurent coefficients of a family of meromorphic functions

Let `F : E → ℂ → ℂ` be a family of functions depending on a parameter in a real normed space, with
`F q` meromorphic at `a` for `q ∈ U`, and holomorphic in a punctured disc of radius `r` about `a`
that does not depend on `q`. One circle in the punctured disc, of radius `0 < ρ < r`, computes the
coefficients of the Laurent expansions at `a` of all the germs `meromorphicGermOf (F q) a`. If `F`
is jointly smooth for `q ∈ U` and `z` on that circle, the results on circle Laurent coefficients of
`EpsilonEridani.Mathematics.Analysis.Complex.Laurent.CircleParameter` therefore carry over to the
coefficients of the Laurent expansion, of its pole part and of the principal part. Smoothness of
the coefficients is stated for finite orders and `∞`, not for the analytic index `ω`.

No common bound on the orders of the poles is needed for a single coefficient. Without such a bound
it is a separate hypothesis that the derivative of the family in a direction `v` is meromorphic at
`a`: only with it can the derivatives of the coefficients be identified with the coefficients of a
meromorphic germ, that of the derivative of the family. The coefficients are differentiable without
it. The holomorphy of that derivative on the punctured disc is a separate hypothesis because the
family is assumed jointly `C¹` only on one circle; for a family jointly `C¹` on the whole punctured
disc it follows from `EpsilonEridani.differentiableOn_fderiv_slice_of_contDiffOn`.

## Main statements

* `ContDiffOn.parametric_coeff_laurentSeries`, `ContDiffOn.parametric_coeff_polePart` and
  `ContDiffOn.parametric_coeff_principalPart`: for `U` open and `m` finite or `∞`, the coefficients
  of the Laurent expansion, of its pole part and of the principal part of the germs are `C^m`.
* `ContDiffOn.hasFDerivAt_coeff_laurentSeries`: for `U` a neighbourhood of `p`, the derivative at
  `p` of a Laurent coefficient is the circle Laurent coefficient of the parameter derivative.
* `ContDiffOn.hasFDerivAt_coeff_polePart` and `ContDiffOn.hasFDerivAt_coeff_principalPart`: the same
  for a coefficient of the pole part and of the principal part.
* `EpsilonEridani.circleLaurentCoeff_fderiv_left_apply`: the value of that derivative in a direction
  `v` is a Laurent coefficient of the derivative of the family in the direction `v`, if the
  parameter derivative is circle integrable and this directional derivative is holomorphic on the
  punctured disc and meromorphic at `a`.
* `ContDiffOn.fderiv_coeff_laurentSeries_apply`, `ContDiffOn.fderiv_coeff_polePart_apply` and
  `ContDiffOn.fderiv_coeff_principalPart_apply`: for `U` a neighbourhood of `p` and a family that
  is jointly `C¹` on one circle in the punctured disc, and if the derivative of the family at `p`
  in the direction `v` is holomorphic on the punctured disc and meromorphic at `a`, the derivatives
  of the coefficients at `p` in the direction `v` are the coefficients for the germ of that
  derivative.
-/

public section

open Filter Metric Set TauCeti Topology EpsilonEridani
open TauCeti.meromorphicGerms (laurentSeries principalPart)
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ → ℂ} {U : Set E} {a : ℂ}
  {r : ℝ≥0∞} {p : E}

/-- Let `U` be open, `0 < ρ < r`, and `m` finite or `∞`. If `F` is jointly `C^m` for `q ∈ U` and `z`
on the circle of radius `ρ` about `a`, and `F q` is holomorphic in the punctured disc of radius `r`
about `a` and meromorphic at `a` for every `q ∈ U`, then the Laurent coefficients of `F q` at `a`
are `C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_laurentSeries {m : ℕ∞} {ρ : ℝ}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : IsOpen U) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ (laurentSeries a (meromorphicGermOf (F q) a)).coeff n) U :=
  (hF.parametric_circleLaurentCoeff hU n).congr fun q hq ↦
    coeff_laurentSeries_eq_circleLaurentCoeff (coe_meromorphicGermOf (hmer q hq)) (hol q hq) hρ
      hρr n

/-- **Differentiation of the Laurent coefficients in a parameter.** Let `U` be a neighbourhood of
`p` and `0 < ρ < r`. If `F` is jointly `C¹` for `q ∈ U` and `z` on the circle of radius `ρ` about
`a`, and `F q` is holomorphic in the punctured disc of radius `r` about `a` and meromorphic at `a`
for every `q ∈ U`, then the derivative at `p` of the `n`-th Laurent coefficient of `F q` at `a` is
the circle Laurent coefficient, on the circle of radius `ρ`, of the derivative of `F` in the
parameter. -/
theorem ContDiffOn.hasFDerivAt_coeff_laurentSeries {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    HasFDerivAt (fun q ↦ (laurentSeries a (meromorphicGermOf (F q) a)).coeff n)
      (circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n) p := by
  refine (hasFDerivAt_circleLaurentCoeff_of_contDiffOn hU hF n).congr_of_eventuallyEq ?_
  filter_upwards [hU] with q hq
  exact coeff_laurentSeries_eq_circleLaurentCoeff (coe_meromorphicGermOf (hmer q hq)) (hol q hq) hρ
    hρr n

/-- **The derivative of a Laurent coefficient in one direction.** Let `0 < ρ < r`. Suppose that
the parameter derivative `z ↦ fderiv ℝ (fun q ↦ F q z) p` is circle integrable on the circle of
radius `ρ` about `a`, and that its value at a vector `v` is holomorphic on the punctured disc of
radius `r` about `a` and meromorphic at `a`. Then its `n`-th Laurent coefficient is the value at
`v` of the circle Laurent coefficient, on the circle of radius `ρ`, of the derivative of `F` in the
parameter at `p`. -/
theorem EpsilonEridani.circleLaurentCoeff_fderiv_left_apply {ρ : ℝ} {v : E}
    (hint : CircleIntegrable (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ)
    (hder_v : DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (eball a r \ {a}))
    (hρ : 0 < ρ) (hρr : ENNReal.ofReal ρ < r)
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (n : ℤ) :
    circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n v =
      (laurentSeries a (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a)).coeff n := by
  rw [ContinuousLinearMap.circleLaurentCoeff_apply hint,
    coeff_laurentSeries_eq_circleLaurentCoeff (coe_meromorphicGermOf hv) hder_v hρ hρr]

/-- **Laurent coefficients commute with differentiation in a parameter.** Let `U` be a
neighbourhood of `p` and `0 < ρ < r`. Suppose that `F` is jointly `C¹` for `q ∈ U` and `z` on the
circle of radius `ρ` about `a`, holomorphic in `z` on the punctured disc of radius `r` about `a`,
and meromorphic at `a` for every `q ∈ U`. If the derivative of `F` at `p` in the direction `v` is
holomorphic on the punctured disc and meromorphic at `a`, then its `n`-th Laurent coefficient is
the derivative at `p` in the direction `v` of the `n`-th Laurent coefficient of `F q`. -/
theorem ContDiffOn.fderiv_coeff_laurentSeries_apply {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) {v : E}
    (hder_v : DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (eball a r \ {a}))
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (n : ℤ) :
    fderiv ℝ (fun q ↦ (laurentSeries a (meromorphicGermOf (F q) a)).coeff n) p v =
      (laurentSeries a (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a)).coeff n := by
  have hcont : ContinuousOn (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) (sphere a |ρ|) :=
    ContinuousOn.uncurry_left (f := fun q z ↦ fderiv ℝ (fun q' ↦ F q' z) q) p
      (mem_interior_iff_mem_nhds.2 hU) hF.differentiableOn_and_continuousOn_fderiv_left.2
  rw [(hF.hasFDerivAt_coeff_laurentSeries hol hmer hU hρ hρr n).fderiv,
    circleLaurentCoeff_fderiv_left_apply hcont.circleIntegrable' hder_v hρ hρr hv]

/-- Under the hypotheses of `ContDiffOn.parametric_coeff_laurentSeries` (`U` open, `0 < ρ < r`, and
`m` finite or `∞`), the coefficients of the pole part of the Laurent expansion of `F q` at `a` are
`C^m` functions of `q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_polePart {m : ℕ∞} {ρ : ℝ}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : IsOpen U) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    ContDiffOn ℝ m
      (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n)
      U := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.parametric_coeff_laurentSeries hol hmer hU hρ hρr n
  · exact contDiffOn_const

/-- Under the hypotheses of `ContDiffOn.hasFDerivAt_coeff_laurentSeries` (`U` a neighbourhood of `p`
and `0 < ρ < r`), the derivative at `p` of the coefficient of degree `n` of the pole part of the
Laurent expansion of `F q` at `a` is, for `n < 0`, the circle Laurent coefficient, on the circle of
radius `ρ`, of the derivative of `F` in the parameter. The coefficients for `n ≥ 0` vanish. -/
theorem ContDiffOn.hasFDerivAt_coeff_polePart {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    HasFDerivAt
      (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n)
      (if n < 0 then circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n else 0) p := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.hasFDerivAt_coeff_laurentSeries hol hmer hU hρ hρr n
  · exact hasFDerivAt_const 0 p

/-- Under the hypotheses of `ContDiffOn.fderiv_coeff_laurentSeries_apply` (`U` a neighbourhood of
`p`, `0 < ρ < r`, and the derivative of `F` at `p` in the direction `v` holomorphic on the punctured
disc and meromorphic at `a`), the derivative at `p` in the direction `v` of a coefficient of the
pole part of the Laurent expansion of `F q` is the coefficient of the pole part of the expansion of
the derivative of `F`. -/
theorem ContDiffOn.fderiv_coeff_polePart_apply {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) {v : E}
    (hder_v : DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (eball a r \ {a}))
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (n : ℤ) :
    fderiv ℝ
        (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n)
        p v =
      (LaurentSeries.polePart ℂ (laurentSeries a
        (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a))).coeff n := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact hF.fderiv_coeff_laurentSeries_apply hol hmer hU hρ hρr hder_v hv n
  · simp

/-- Under the hypotheses of `ContDiffOn.parametric_coeff_laurentSeries` (`U` open, `0 < ρ < r`, and
`m` finite or `∞`), the coefficients of the principal part of `F q` at `a` are `C^m` functions of
`q ∈ U`. -/
theorem ContDiffOn.parametric_coeff_principalPart {m : ℕ∞} {ρ : ℝ}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : IsOpen U) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (i : ℕ) :
    ContDiffOn ℝ m (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i) U := by
  simpa only [meromorphicGerms.coeff_polePart_laurentSeries_neg] using
    hF.parametric_coeff_polePart hol hmer hU hρ hρr (-i)

/-- Under the hypotheses of `ContDiffOn.hasFDerivAt_coeff_laurentSeries` (`U` a neighbourhood of `p`
and `0 < ρ < r`), the derivative at `p` of the `i`-th coefficient of the principal part of `F q` at
`a` is, for `i ≠ 0`, the circle Laurent coefficient of degree `-i`, on the circle of radius `ρ`, of
the derivative of `F` in the parameter. The coefficient for `i = 0` vanishes. -/
theorem ContDiffOn.hasFDerivAt_coeff_principalPart {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (i : ℕ) :
    HasFDerivAt (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i)
      (if i = 0 then 0 else circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ (-i))
      p := by
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    simpa only [hi, meromorphicGerms.coeff_zero_principalPart] using hasFDerivAt_const (0 : ℂ) p
  · have hlt : (-(i : ℤ)) < 0 := by omega
    have h := hF.hasFDerivAt_coeff_polePart hol hmer hU hρ hρr (-(i : ℤ))
    rw [ite_eq_left hlt] at h
    rw [ite_eq_right hi]
    simpa only [← meromorphicGerms.coeff_polePart_laurentSeries_neg] using h

/-- Under the hypotheses of `ContDiffOn.fderiv_coeff_laurentSeries_apply` (`U` a neighbourhood of
`p`, `0 < ρ < r`, and the derivative of `F` at `p` in the direction `v` holomorphic on the punctured
disc and meromorphic at `a`), the derivative at `p` in the direction `v` of a coefficient of the
principal part of `F q` is the coefficient of the principal part of the derivative of `F`. -/
theorem ContDiffOn.fderiv_coeff_principalPart_apply {ρ : ℝ}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a |ρ|))
    (hol : ∀ q ∈ U, DifferentiableOn ℂ (F q) (eball a r \ {a}))
    (hmer : ∀ q ∈ U, MeromorphicAt (F q) a) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) {v : E}
    (hder_v : DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (eball a r \ {a}))
    (hv : MeromorphicAt (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a) (i : ℕ) :
    fderiv ℝ (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i) p v =
      (principalPart (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a)).coeff i := by
  simpa only [meromorphicGerms.coeff_polePart_laurentSeries_neg] using
    hF.fderiv_coeff_polePart_apply hol hmer hU hρ hρr hder_v hv (-i)
