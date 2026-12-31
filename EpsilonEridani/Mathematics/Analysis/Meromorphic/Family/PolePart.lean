/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Meromorphic.Family.Basic
public import EpsilonEridani.Mathematics.Analysis.Meromorphic.Germ
public import EpsilonEridani.Mathematics.RingTheory.LaurentSeries.PolePart
public import TauCeti.Analysis.Meromorphic.LaurentSeries
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.Parameter
import EpsilonEridani.Mathematics.Analysis.Meromorphic.PrincipalPartExtensions
import EpsilonEridani.Mathematics.Topology.MetricSpace.EBallExtensions
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Differentiation of the pole part of a family of meromorphic functions

A dimensionally regularised Feynman integral is a function `F p ε` of the external momenta and
masses `p` and of the regulator `ε`, meromorphic at `ε = 0`. Minimal subtraction removes its pole
part in `ε`, separately at each `p`. This file proves that, for a `C¹` family on a neighbourhood of
`p`, the pole part **commutes with differentiation in `p`**: the pole part of `∂F/∂p` is the
derivative of the pole part of `F`. It is the property of minimal subtraction from which the
locality of counterterms is derived, by differentiating often enough in the external momenta to
remove the overall divergence.

The property is not automatic, because the pole part is taken pointwise in `p`. For
`F p ε = (ε - p)⁻¹` with `p` real, the pole at `ε = p` moves through `ε = 0`: the pole part at
`ε = 0` is `ε⁻¹` for `p = 0` and zero otherwise, which is not even continuous in `p`.
`EpsilonEridani.IsMeromorphicFamilyOn m F a r k U` records what is needed: `F` is jointly `C^m` for
`p ∈ U` and `ε` in a punctured disc of radius `r` about `a` that does not depend on `p`, holomorphic
in `ε` there, and of order at least `k` at `a`, for one `k` for all `p ∈ U`. If `r > 0` and `m ≥ 1`,
the Laurent coefficients of all `F p` are integrals over one circle and can be differentiated under
the integral sign at every `p` of which `U` is a neighbourhood. There the pole part commutes with
the derivative.

If `U` is open, `r > 0` and the index `m` is a natural number or `∞`, the pole part of a `C^m`
family is again a `C^m` family with the same `k` and `U`, on the whole punctured plane. The
smoothness of the pole part is that of circle integrals depending on a parameter, which is not
stated for the analytic index `ω`.

The values of a family are here in `ℂ`. The germ of `F p` at `a` is `meromorphicGermOf (F p) a`,
defined for every `p`, and the pole part of `F p` is the principal part of this germ, as a
polynomial in `(z - a)⁻¹`, or the pole part of its Laurent expansion.

The expansion and the principal part are Tau Ceti's: `TauCeti.meromorphicGerms.laurentSeries` is the
Laurent expansion of a germ and `TauCeti.meromorphicGerms.principalPart` its principal part, whose
degree is bounded by the order of the pole
(`TauCeti.meromorphicGerms.natDegree_principalPart_mk_le`) and which leaves an analytic remainder
(`TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart`). The smoothness and
the derivatives of single coefficients, which need no common bound `k`, are in
`EpsilonEridani.Mathematics.Analysis.Complex.Laurent.Parameter`.

## Main statements

* `EpsilonEridani.IsMeromorphicFamilyOn.natDegree_principalPart_le`: the principal parts of the
  members, as polynomials in `(z - a)⁻¹`, have degree at most `(-k).toNat`.

In the remaining statements `r > 0`. Those on closure and smoothness are for `U` open and `m` finite
or `∞`, and those on the derivative at `p` are for a `C¹` family and `U` a neighbourhood of `p`.

* `EpsilonEridani.IsMeromorphicFamilyOn.eval_principalPart_inv_sub` and
  `EpsilonEridani.IsMeromorphicFamilyOn.sub_eval_principalPart_inv_sub`: the pole part of a `C^m`
  family is a `C^m` family on the whole punctured plane, and the family minus its pole part is one
  of order at least `0`.
* `EpsilonEridani.IsMeromorphicFamilyOn.contDiffOn_uncurry_eval_principalPart`: the value at `w` of
  the principal part of a `C^m` family is jointly `C^m` in the parameter and `w`.
* `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_coeff_polePart_apply` and
  `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_eval_principalPart_apply`: the pole part of a `C¹`
  family commutes with differentiation in the parameter, for the formal Laurent series and for the
  polynomial in `(z - a)⁻¹`.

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

namespace EpsilonEridani.IsMeromorphicFamilyOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ → ℂ} {a : ℂ} {r : ℝ≥0∞}
  {k : ℤ} {U : Set E} {p : E}

/-- The degree of the principal part of a member of the family is bounded uniformly on `U`. -/
theorem natDegree_principalPart_le {m : WithTop ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
    (hp : p ∈ U) : (principalPart (meromorphicGermOf (F p) a)).natDegree ≤ (-k).toNat := by
  rw [meromorphicGermOf_eq_mk (h.meromorphicAt p hp)]
  exact meromorphicGerms.natDegree_principalPart_mk_le _
    ((WithTop.coe_le_coe.2 (by omega)).trans (h.le_meromorphicOrderAt p hp))

/-- The value of the principal part at `w` is a finite sum of coefficients over a range that does
not depend on the parameter. -/
private theorem eval_principalPart_eq_sum {m : WithTop ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
    (hp : p ∈ U) (w : ℂ) :
    (principalPart (meromorphicGermOf (F p) a)).eval w =
      ∑ i ∈ Finset.range ((-k).toNat + 1),
        w ^ i • (principalPart (meromorphicGermOf (F p) a)).coeff i := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le (h.natDegree_principalPart_le hp)) w,
    smul_eq_mul, mul_comm]

/-- Let `U` be open, `r > 0` and `m` finite or `∞`. The value at `w` of the principal part of a
`C^m` family is jointly `C^m` in the parameter `q ∈ U` and in `w`. -/
theorem contDiffOn_uncurry_eval_principalPart {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) :
    ContDiffOn ℝ m (Function.uncurry fun q w ↦ (principalPart (meromorphicGermOf (F q) a)).eval w)
      (U ×ˢ univ) :=
  (ContDiffOn.sum fun i _ ↦ (contDiffOn_snd.pow i).smul
    ((h.contDiffOn.parametric_coeff_principalPart h.differentiableOn
      h.meromorphicAt hU hr i).comp contDiffOn_fst
        mapsTo_fst_prod)).congr fun x hx ↦ h.eval_principalPart_eq_sum hx.1 x.2

/-- **Minimal subtraction commutes with differentiation in a parameter**, for formal Laurent series.
Let `U` be a neighbourhood of `p` and `r > 0`. The coefficients of the pole part of a `C¹` family
have as derivatives at `p` in the direction `v` the coefficients of the pole part of the derivative
of the family at `p` in the direction `v`. -/
theorem fderiv_coeff_polePart_apply (h : IsMeromorphicFamilyOn 1 F a r k U) (hU : U ∈ 𝓝 p)
    (hr : 0 < r) (v : E) (n : ℤ) :
    fderiv ℝ (fun q ↦
        (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n) p v =
      (LaurentSeries.polePart ℂ (laurentSeries a
        (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a))).coeff n := by
  have h' := (h.mono (m := 0 + 1) (by simp) le_rfl le_rfl interior_subset).fderiv_left_apply
    isOpen_interior hr v
  exact h.contDiffOn.fderiv_coeff_polePart_apply h.differentiableOn h.meromorphicAt hU hr
    (h'.meromorphicAt p (mem_interior_iff_mem_nhds.2 hU)) n

/-- **Minimal subtraction commutes with differentiation in a parameter**, for functions. Let `U` be
a neighbourhood of `p` and `r > 0`. The derivative at `p` in the direction `v` of the value at `w`
of the principal part of a `C¹` family is the value at `w` of the principal part of the derivative
of the family at `p` in the direction `v`. For `w = (z - a)⁻¹` both sides are pole parts, as
functions of `z`. -/
theorem fderiv_eval_principalPart_apply (h : IsMeromorphicFamilyOn 1 F a r k U) (hU : U ∈ 𝓝 p)
    (hr : 0 < r) (v : E) (w : ℂ) :
    fderiv ℝ (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).eval w) p v =
      (principalPart
        (meromorphicGermOf (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a)).eval w := by
  have hp : p ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have h' := (h.mono (m := 0 + 1) (by simp) le_rfl le_rfl interior_subset).fderiv_left_apply
    isOpen_interior hr v
  have hsum : (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).eval w) =ᶠ[𝓝 p] fun q ↦
      ∑ i ∈ Finset.range ((-k).toNat + 1),
        w ^ i • (principalPart (meromorphicGermOf (F q) a)).coeff i := by
    filter_upwards [hU] with q hq using h.eval_principalPart_eq_sum hq w
  obtain ⟨ρ, hρ, hρr, -⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  have hcoeff := h.contDiffOn.hasFDerivAt_coeff_principalPart h.differentiableOn h.meromorphicAt hU
    hρ hρr
  rw [((HasFDerivAt.fun_sum fun i _ ↦ (hcoeff i).const_smul (w ^ i)).congr_of_eventuallyEq
    hsum).fderiv, h'.eval_principalPart_eq_sum hp w]
  simp only [sum_apply, smul_apply, ← (hcoeff _).fderiv,
    h.contDiffOn.fderiv_coeff_principalPart_apply
    h.differentiableOn h.meromorphicAt hU hr (h'.meromorphicAt p hp)]

/-- **Closure under the pole part.** Let `U` be open, `r > 0` and `m` finite or `∞`. The pole part
of a `C^m` family, as a function of `p` and `z`, is a `C^m` family with the same bound on the order.
It is a polynomial in `(z - a)⁻¹`, so it is a family on the whole punctured plane, whatever the
radius `r` for `F`. -/
theorem eval_principalPart_inv_sub {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U) (hU : IsOpen U)
    (hr : 0 < r) :
    IsMeromorphicFamilyOn m
      (fun p z ↦ (principalPart (meromorphicGermOf (F p) a)).eval (z - a)⁻¹) a ⊤ k U := by
  have hne : ∀ x ∈ U ×ˢ (eball a ⊤ \ {a}), x.2 - a ≠ 0 := fun x hx ↦ sub_ne_zero.2 hx.2.2
  refine ⟨?_, fun p _ z hz ↦ ?_, fun p _ ↦ meromorphicAt_eval_inv_sub _ a, fun p hp ↦ ?_⟩
  · exact (h.contDiffOn_uncurry_eval_principalPart hU hr).comp
      (contDiffOn_fst.prodMk ((contDiffOn_snd.sub contDiffOn_const).inv hne))
        fun x hx ↦ ⟨hx.1, mem_univ _⟩
  · have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ (z - a)⁻¹) z :=
      (differentiableAt_id.sub_const a).inv (sub_ne_zero.2 hz.2)
    exact ((Polynomial.differentiableAt (principalPart (meromorphicGermOf (F p) a))).comp z
      hsub).differentiableWithinAt
  · by_cases hP : principalPart (meromorphicGermOf (F p) a) = 0
    · simp [hP, meromorphicOrderAt_const]
    · rw [meromorphicOrderAt_eval_inv_sub hP]
      have hdeg : (principalPart (meromorphicGermOf (F p) a)).natDegree ≠ 0 := fun h0 ↦ hP <| by
        rw [eq_C_of_natDegree_eq_zero h0, meromorphicGerms.coeff_zero_principalPart, C_0]
      have := h.natDegree_principalPart_le hp
      exact WithTop.coe_le_coe.2 (by omega)

/-- **The subtracted family has no pole.** Let `U` be open, `r > 0` and `m` finite or `∞`. A `C^m`
family minus its pole part is a `C^m` family on the same punctured disc, of order at least `0`. -/
theorem sub_eval_principalPart_inv_sub {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) :
    IsMeromorphicFamilyOn m
      (fun p z ↦ F p z - (principalPart (meromorphicGermOf (F p) a)).eval (z - a)⁻¹) a r 0 U := by
  have hsub := h.sub ((h.eval_principalPart_inv_sub hU hr).mono le_rfl le_top le_rfl subset_rfl)
  refine ⟨hsub.contDiffOn, hsub.differentiableOn, hsub.meromorphicAt, fun p hp ↦ ?_⟩
  obtain ⟨g, hg, hFg⟩ := (h.meromorphicAt p hp).exists_analyticAt_sub_eval_principalPart_inv_sub
  exact hg.meromorphicOrderAt_nonneg.trans_eq (meromorphicOrderAt_congr hFg).symm

end EpsilonEridani.IsMeromorphicFamilyOn
