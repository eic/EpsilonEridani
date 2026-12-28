/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.MeromorphicGerm
public import EpsilonEridani.Mathematics.RingTheory.LaurentSeries.PolePart
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricCircleIntegralExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Parameter.Deriv
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Topology.MetricSpace.EBall

/-!
# Smooth families of meromorphic functions, and differentiation of the pole part

A dimensionally regularised Feynman integral is a function `F p ε` of the external momenta and
masses `p` and of the regulator `ε`, meromorphic at `ε = 0`. Minimal subtraction removes its pole
part in `ε`, separately at each `p`. This file proves that the pole part **commutes with
differentiation in `p`**: the pole part of `∂F/∂p` is the derivative of the pole part of `F`. It is
the property of minimal subtraction from which the locality of counterterms is derived, by
differentiating often enough in the external momenta to remove the overall divergence.

The property is not automatic, because the pole part is taken pointwise in `p`. For
`F p ε = (ε - p)⁻¹` with `p` real, the pole at `ε = p` moves through `ε = 0`: the pole part at
`ε = 0` is `ε⁻¹` for `p = 0` and zero otherwise, which is not even continuous in `p`.
`MeromorphicFamilyOn m F a r k U` records what is needed:

* `F` is jointly `C^m` for `p ∈ U` and `ε` in a punctured disc of radius `r` about `a`, and
  holomorphic in `ε` there; the punctured disc does not depend on `p`, so no pole can reach `a`;
* `F p` is meromorphic at `a` of order at least `k`, for one `k` for all `p ∈ U`.

One circle then computes the Laurent coefficients of every `F p`, and they can be differentiated
under the integral sign. The derivative of a family in a fixed direction is again a family of this
kind, with the same `r`, `k` and `U` and one degree of smoothness less
(`MeromorphicFamilyOn.fderiv_apply`), so the statements can be iterated.

The families of germs are written `φ : E → TauCeti.meromorphicGerms ℂ a`, with `F p` a
representative of `φ p`.

## Main definitions

* `EpsilonEridani.MeromorphicFamilyOn`: a `C^m` family of functions meromorphic at `a`.

## Main statements

* `EpsilonEridani.meromorphicFamilyOn_zpow_mul`: `(z - a) ^ k * G p z` is such a family when `G` is
  `C^m`, and holomorphic in `z` on a full disc.
* `EpsilonEridani.MeromorphicFamilyOn.contDiffOn_coeff_laurentSeries`: the Laurent coefficients are
  `C^m` functions of the parameter.
* `EpsilonEridani.MeromorphicFamilyOn.contDiffOn_eval_principalPart`: so is the value of the pole
  part.
* `EpsilonEridani.MeromorphicFamilyOn.fderiv_coeff_laurentSeries_apply`: the Laurent coefficients of
  the derivative are the derivatives of the Laurent coefficients.
* `EpsilonEridani.MeromorphicFamilyOn.fderiv_coeff_polePart_apply` and
  `EpsilonEridani.MeromorphicFamilyOn.fderiv_eval_principalPart_apply`: the pole part commutes with
  differentiation in the parameter, for the formal Laurent series and for the polynomial in
  `(z - a)⁻¹`.

## References

* J. C. Collins, "Structure of counterterms in dimensional regularization", *Nucl. Phys. B* **80**
  (1974) 341.
* W. E. Caswell and A. D. Kennedy, "Simple approach to renormalization theory", *Phys. Rev. D*
  **25** (1982) 392.
-/

public section

open Filter Metric Polynomial Set TauCeti Topology
open TauCeti.meromorphicGerms (laurentSeries principalPart)
open scoped ENNReal

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ → ℂ} {a : ℂ} {r : ℝ≥0∞}
  {k : ℤ} {U : Set E} {p : E}

/-- A circle about the centre lies in every larger punctured disc. -/
private theorem sphere_subset_eball_sdiff_center {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) : sphere a ρ ⊆ eball a r \ {a} := by
  simpa only [closedBall_zero] using sphere_subset_eball_sdiff_closedBall (c := a) hρ hρr

/-- An integer power of the coordinate is real-smooth away from the centre. -/
private theorem contDiffOn_sub_zpow {m : WithTop ℕ∞} {D : Set ℂ} (hD : a ∉ D) (j : ℤ) :
    ContDiffOn ℝ m (fun z : ℂ ↦ (z - a) ^ j) D := fun z hz ↦ by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ (z - a) ^ j) z :=
    (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 (ne_of_mem_of_not_mem hz hD))
  exact (han.contDiffAt.restrict_scalars ℝ).contDiffWithinAt

/-- `MeromorphicFamilyOn m F a r k U` says that `F p`, for `p ∈ U`, is a **`C^m` family of functions
meromorphic at `a`**: it is jointly `C^m` in `p ∈ U` and `z` in the punctured disc of radius `r`
about `a`, it is holomorphic in `z` there, and it is meromorphic at `a` of order at least `k`. The
radius `r` and the bound `k` are the same for all `p ∈ U`. -/
structure MeromorphicFamilyOn (m : WithTop ℕ∞) (F : E → ℂ → ℂ) (a : ℂ) (r : ℝ≥0∞) (k : ℤ)
    (U : Set E) : Prop where
  /-- The family is jointly `C^m` on the product of `U` and the punctured disc. -/
  contDiffOn : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a}))
  /-- Each member is holomorphic on the punctured disc. -/
  differentiableOn : ∀ p ∈ U, DifferentiableOn ℂ (F p) (eball a r \ {a})
  /-- Each member is meromorphic at the centre. -/
  meromorphicAt : ∀ p ∈ U, MeromorphicAt (F p) a
  /-- The order of the pole is bounded uniformly on `U`. -/
  le_meromorphicOrderAt : ∀ p ∈ U, (k : WithTop ℤ) ≤ meromorphicOrderAt (F p) a

/-- **Families with an explicit pole.** If `G` is jointly `C^m` on the product of `U` and a disc
about `a`, and holomorphic in `z` on that disc, then `(z - a) ^ k * G p z` is a `C^m` family of
functions meromorphic at `a` of order at least `k`. -/
theorem meromorphicFamilyOn_zpow_mul {m : WithTop ℕ∞} {G : E → ℂ → ℂ} (hr : 0 < r)
    (hG : ContDiffOn ℝ m G.uncurry (U ×ˢ eball a r))
    (hol : ∀ p ∈ U, DifferentiableOn ℂ (G p) (eball a r)) (k : ℤ) :
    MeromorphicFamilyOn m (fun p z ↦ (z - a) ^ k * G p z) a r k U := by
  have hpow : DifferentiableOn ℂ (fun z : ℂ ↦ (z - a) ^ k) (eball a r \ {a}) := by
    have hsub : DifferentiableOn ℂ (fun z ↦ z - a) (eball a r \ {a}) := by fun_prop
    exact hsub.zpow (Or.inl fun z hz ↦ sub_ne_zero.2 hz.2)
  have hm : MeromorphicAt (fun z : ℂ ↦ (z - a) ^ k) a := by fun_prop
  have han : ∀ p ∈ U, AnalyticAt ℂ (G p) a := fun p hp ↦
    (hol p hp).analyticAt (eball_mem_nhds a hr)
  refine ⟨?_, fun p hp ↦ hpow.mul ((hol p hp).mono sdiff_subset),
    fun p hp ↦ hm.mul (han p hp).meromorphicAt, fun p hp ↦ ?_⟩
  · exact ((contDiffOn_sub_zpow (by simp) k).comp contDiffOn_snd (mapsTo_snd_prod (s := U))).mul
      (hG.mono (prod_mono_right sdiff_subset))
  · rw [fun_meromorphicOrderAt_mul hm (han p hp).meromorphicAt,
      fun_meromorphicOrderAt_zpow_id_sub_const]
    exact le_add_of_nonneg_right (han p hp).meromorphicOrderAt_nonneg

namespace MeromorphicFamilyOn

/-- A family remains one with less smoothness, on a smaller punctured disc, with a smaller bound on
the order, and on a smaller set of parameters. -/
theorem mono {m n : WithTop ℕ∞} {s : ℝ≥0∞} {j : ℤ} {V : Set E} (h : MeromorphicFamilyOn n F a r k U)
    (hmn : m ≤ n) (hsr : s ≤ r) (hjk : j ≤ k) (hVU : V ⊆ U) : MeromorphicFamilyOn m F a s j V := by
  have hD : eball a s \ {a} ⊆ eball a r \ {a} := sdiff_subset_sdiff_left (eball_subset_eball hsr)
  exact ⟨(h.contDiffOn.of_le hmn).mono (prod_mono hVU hD),
    fun p hp ↦ (h.differentiableOn p (hVU hp)).mono hD, fun p hp ↦ h.meromorphicAt p (hVU hp),
    fun p hp ↦ (WithTop.coe_le_coe.2 hjk).trans (h.le_meromorphicOrderAt p (hVU hp))⟩

/-- The integrand of a circle Laurent coefficient is as smooth as the family. -/
private theorem contDiffOn_zpow_smul {m : WithTop ℕ∞} (h : MeromorphicFamilyOn m F a r k U) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ENNReal.ofReal ρ < r) (j : ℤ) :
    ContDiffOn ℝ m (Function.uncurry fun q z ↦ (z - a) ^ j • F q z) (U ×ˢ sphere a |ρ|) := by
  have hsub := sphere_subset_eball_sdiff_center (a := a) hρ hρr
  rw [abs_of_pos hρ]
  exact ((contDiffOn_sub_zpow (fun ha ↦ (hsub ha).2 rfl) j).comp contDiffOn_snd
    (mapsTo_snd_prod (s := U))).smul (h.contDiffOn.mono (prod_mono_right hsub))

/-- The circle Laurent coefficients of a `C¹` family, on a circle inside the punctured disc, are
differentiable in the parameter, and the derivative is the circle Laurent coefficient of the
derivative of the family. -/
theorem hasFDerivAt_circleLaurentCoeff (h : MeromorphicFamilyOn 1 F a r k U) (hU : IsOpen U)
    (hp : p ∈ U) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    HasFDerivAt (fun q ↦ circleLaurentCoeff (F q) a ρ n)
      (circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n) p := by
  have hsub := sphere_subset_eball_sdiff_center (a := a) hρ hρr
  have hdiff : ∀ z ∈ sphere a ρ, DifferentiableAt ℝ (fun q ↦ F q z) p := fun z hz ↦
    ((h.contDiffOn.comp (contDiff_prodMk_left z).contDiffOn fun q hq ↦ ⟨hq, hsub hz⟩).contDiffAt
      (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hint := (hasFDerivAt_circleIntegral_of_contDiffOn (hU.mem_nhds hp)
    (h.contDiffOn_zpow_smul hρ hρr (-n - 1))).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  rw [circleIntegral.integral_congr hρ.le fun z hz ↦ fderiv_fun_const_smul (hdiff z hz) _] at hint
  simp only [circleLaurentCoeff_def]
  exact hint

/-- The derivative in the direction `v` of a circle Laurent coefficient of a `C¹` family is the
circle Laurent coefficient of the derivative of the family in the direction `v`. -/
theorem fderiv_circleLaurentCoeff_apply (h : MeromorphicFamilyOn 1 F a r k U) (hU : IsOpen U)
    (hp : p ∈ U) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ENNReal.ofReal ρ < r) (n : ℤ) (v : E) :
    fderiv ℝ (fun q ↦ circleLaurentCoeff (F q) a ρ n) p v =
      circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a ρ n := by
  have hsub := sphere_subset_eball_sdiff_center (a := a) hρ hρr
  have hcont : ContinuousOn (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) (sphere a ρ) :=
    (ContDiffOn.fderiv_left (n := 0) hU (by simpa using h.contDiffOn)).continuousOn.comp
      (by fun_prop : Continuous fun z : ℂ ↦ (p, z)).continuousOn fun z hz ↦ ⟨hp, hsub hz⟩
  have ha : a ∉ sphere a |ρ| := by simpa [eq_comm] using hρ.ne'
  have hint := (hcont.circleIntegrable hρ.le).sub_zpow_smul (-n - 1) ha
  rw [(h.hasFDerivAt_circleLaurentCoeff hU hp hρ hρr n).fderiv, circleLaurentCoeff_def,
    circleLaurentCoeff_def, smul_apply, ContinuousLinearMap.circleIntegral_apply hint]
  simp only [smul_apply]

/-- **Closure under differentiation.** The derivative in the direction `v` of a `C^(m+1)` family of
functions meromorphic at `a` is a `C^m` family, on the same punctured disc and with the same bound
on the order. In particular it is meromorphic at `a`. -/
theorem fderiv_apply {m : WithTop ℕ∞} (h : MeromorphicFamilyOn (m + 1) F a r k U) (hU : IsOpen U)
    (hr : 0 < r) (v : E) :
    MeromorphicFamilyOn m (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p v) a r k U := by
  have hD : IsOpen (eball a r \ {a}) := isOpen_eball.sdiff isClosed_singleton
  have h1 : MeromorphicFamilyOn 1 F a r k U := h.mono le_add_self le_rfl le_rfl subset_rfl
  have hol (p : E) (hp : p ∈ U) :
      DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (eball a r \ {a}) := fun z hz ↦
    (ContinuousLinearMap.differentiableAt_comp_of_map_smul (ContinuousLinearMap.apply ℝ ℂ v)
      (fun c L ↦ by simp) ((h1.contDiffOn.differentiableOn_fderiv_slice hU hD h1.differentiableOn
        hp).differentiableAt (hD.mem_nhds hz))).differentiableWithinAt
  obtain ⟨ρ, hρ, hρr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 hρr.1
  have hmer (p : E) (hp : p ∈ U) :=
    (meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero
      (hol p hp) hρ0 hρr.2 k).2 fun n hn ↦ by
      rw [← h1.fderiv_circleLaurentCoeff_apply hU hp hρ0 hρr.2]
      have hzero : (fun q ↦ circleLaurentCoeff (F q) a ρ n) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact (meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero
          (h.differentiableOn q hq) hρ0 hρr.2 k).1
            ⟨h.meromorphicAt q hq, h.le_meromorphicOrderAt q hq⟩ n hn
      simp [hzero.fderiv_eq]
  exact ⟨(h.contDiffOn.fderiv_left hU).clm_apply contDiffOn_const, hol,
    fun p hp ↦ (hmer p hp).1, fun p hp ↦ (hmer p hp).2⟩

section Germ

variable {φ : E → meromorphicGerms ℂ a} {ψ : meromorphicGerms ℂ a}

/-- The Laurent coefficients of a `C^m` family of meromorphic germs are `C^m` functions of the
parameter. -/
theorem contDiffOn_coeff_laurentSeries {m : ℕ∞} (h : MeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ (laurentSeries a (φ q)).coeff n) U := by
  obtain ⟨ρ, hρ, hρr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 hρr.1
  refine (((h.contDiffOn_zpow_smul hρ0 hρr.2 (-n - 1)).parametric_circleIntegral hU).const_smul
    (2 * Real.pi * Complex.I : ℂ)⁻¹).congr fun q hq ↦ ?_
  rw [meromorphicGerms.coeff_laurentSeries_eq_circleLaurentCoeff (hφ q hq)
    (h.differentiableOn q hq) hρ0 hρr.2, circleLaurentCoeff_def]

/-- **Laurent coefficients commute with differentiation in a parameter.** The derivative in the
direction `v` of the `n`-th Laurent coefficient of a `C¹` family is the `n`-th Laurent coefficient
of the derivative of the family in the direction `v`. -/
theorem fderiv_coeff_laurentSeries_apply (h : MeromorphicFamilyOn 1 F a r k U) (hU : IsOpen U)
    (hr : 0 < r) (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (hp : p ∈ U) {v : E}
    (hψ : (ψ : Germ (𝓝[≠] a) ℂ) = fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (n : ℤ) :
    fderiv ℝ (fun q ↦ (laurentSeries a (φ q)).coeff n) p v = (laurentSeries a ψ).coeff n := by
  obtain ⟨ρ, hρ, hρr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 hρr.1
  have hcoeff : (fun q ↦ (laurentSeries a (φ q)).coeff n) =ᶠ[𝓝 p]
      fun q ↦ circleLaurentCoeff (F q) a ρ n := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact meromorphicGerms.coeff_laurentSeries_eq_circleLaurentCoeff (hφ q hq)
      (h.differentiableOn q hq) hρ0 hρr.2 n
  have h' : MeromorphicFamilyOn 0 (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p v) a r k U :=
    (h.mono (by simp) le_rfl le_rfl subset_rfl).fderiv_apply hU hr v
  rw [hcoeff.fderiv_eq, h.fderiv_circleLaurentCoeff_apply hU hp hρ0 hρr.2,
    meromorphicGerms.coeff_laurentSeries_eq_circleLaurentCoeff hψ (h'.differentiableOn p hp) hρ0
      hρr.2]

/-- **Minimal subtraction commutes with differentiation in a parameter**, for formal Laurent
series: the coefficients of the pole part of a `C¹` family have as derivatives in the direction `v`
the coefficients of the pole part of the derivative of the family in the direction `v`. -/
theorem fderiv_coeff_polePart_apply (h : MeromorphicFamilyOn 1 F a r k U) (hU : IsOpen U)
    (hr : 0 < r) (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (hp : p ∈ U) {v : E}
    (hψ : (ψ : Germ (𝓝[≠] a) ℂ) = fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (n : ℤ) :
    fderiv ℝ (fun q ↦ (LaurentSeries.polePart ℂ (laurentSeries a (φ q))).coeff n) p v =
      (LaurentSeries.polePart ℂ (laurentSeries a ψ)).coeff n := by
  simp only [LaurentSeries.coeff_polePart]
  split_ifs
  · exact h.fderiv_coeff_laurentSeries_apply hU hr hφ hp hψ n
  · simp

/-- The degree of the principal part of a family is bounded uniformly on `U`, so that its value at
`w` is a finite sum of coefficients over a range that does not depend on the parameter. -/
private theorem eval_principalPart_eq_sum {m : WithTop ℕ∞} (h : MeromorphicFamilyOn m F a r k U)
    (hp : p ∈ U) {χ : meromorphicGerms ℂ a} (hχ : (χ : Germ (𝓝[≠] a) ℂ) = F p) (w : ℂ) :
    (principalPart χ).eval w =
      ∑ i ∈ Finset.range ((-k).toNat + 1), (principalPart χ).coeff i * w ^ i := by
  obtain rfl : χ = meromorphicGerms.mk (F p) (h.meromorphicAt p hp) :=
    Subtype.ext (hχ.trans (meromorphicGerms.coe_mk _ _).symm)
  exact eval_eq_sum_range' (Nat.lt_succ_of_le (meromorphicGerms.natDegree_principalPart_mk_le _
    ((WithTop.coe_le_coe.2 (by omega)).trans (h.le_meromorphicOrderAt p hp)))) w

/-- The coefficients of the principal part of a `C^m` family are `C^m` functions of the
parameter. -/
theorem contDiffOn_coeff_principalPart {m : ℕ∞} (h : MeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (i : ℕ) :
    ContDiffOn ℝ m (fun q ↦ (principalPart (φ q)).coeff i) U := by
  rcases eq_or_ne i 0 with rfl | hi
  · simpa only [meromorphicGerms.coeff_zero_principalPart] using contDiffOn_const
  · simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
      h.contDiffOn_coeff_laurentSeries hU hr hφ _

/-- The value at `w` of the principal part of a `C^m` family is a `C^m` function of the parameter.
For `w = (z - a)⁻¹` it is the pole part of the family as a function of `z`. -/
theorem contDiffOn_eval_principalPart {m : ℕ∞} (h : MeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (w : ℂ) :
    ContDiffOn ℝ m (fun q ↦ (principalPart (φ q)).eval w) U :=
  (ContDiffOn.sum fun i _ ↦ (h.contDiffOn_coeff_principalPart hU hr hφ i).mul
    contDiffOn_const).congr fun q hq ↦ h.eval_principalPart_eq_sum hq (hφ q hq) w

/-- **Minimal subtraction commutes with differentiation in a parameter**, for functions: the
derivative in the direction `v` of the value at `w` of the pole part of a `C¹` family is the value
at `w` of the pole part of the derivative of the family in the direction `v`. For `w = (z - a)⁻¹`
both sides are functions of `z`. -/
theorem fderiv_eval_principalPart_apply (h : MeromorphicFamilyOn 1 F a r k U) (hU : IsOpen U)
    (hr : 0 < r) (hφ : ∀ q ∈ U, (φ q : Germ (𝓝[≠] a) ℂ) = F q) (hp : p ∈ U) {v : E}
    (hψ : (ψ : Germ (𝓝[≠] a) ℂ) = fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) (w : ℂ) :
    fderiv ℝ (fun q ↦ (principalPart (φ q)).eval w) p v = (principalPart ψ).eval w := by
  have h' : MeromorphicFamilyOn 0 (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p v) a r k U :=
    (h.mono (by simp) le_rfl le_rfl subset_rfl).fderiv_apply hU hr v
  have hdiff (i : ℕ) : DifferentiableAt ℝ (fun q ↦ (principalPart (φ q)).coeff i) p :=
    ((h.contDiffOn_coeff_principalPart (m := 1) hU hr hφ i).contDiffAt
      (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hcoeff (i : ℕ) :
      fderiv ℝ (fun q ↦ (principalPart (φ q)).coeff i) p v = (principalPart ψ).coeff i := by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [meromorphicGerms.coeff_zero_principalPart]
    · simpa only [← meromorphicGerms.coeff_laurentSeries_neg _ hi] using
        h.fderiv_coeff_laurentSeries_apply hU hr hφ hp hψ _
  have hsum : (fun q ↦ (principalPart (φ q)).eval w) =ᶠ[𝓝 p]
      fun q ↦ ∑ i ∈ Finset.range ((-k).toNat + 1), (principalPart (φ q)).coeff i * w ^ i := by
    filter_upwards [hU.mem_nhds hp] with q hq using h.eval_principalPart_eq_sum hq (hφ q hq) w
  rw [hsum.fderiv_eq, h'.eval_principalPart_eq_sum hp hψ w,
    fderiv_fun_sum fun i _ ↦ (hdiff i).mul_const _, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_mul_const (hdiff i), smul_apply, hcoeff i, smul_eq_mul, mul_comm]

end Germ

end MeromorphicFamilyOn

end EpsilonEridani
