/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.Parameter
public import EpsilonEridani.Mathematics.Analysis.Meromorphic.Germ
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.ZPowExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.MeromorphicGerm
import EpsilonEridani.Mathematics.Analysis.Complex.Parameter.Deriv
import EpsilonEridani.Mathematics.Analysis.Meromorphic.OrderExtensions
import EpsilonEridani.Mathematics.Topology.MetricSpace.EBallExtensions
import Mathlib.Analysis.Calculus.Deriv.Polynomial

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
`IsMeromorphicFamilyOn m F a r k U` records what is needed:

* `F` is jointly `C^m` for `p ∈ U` and `ε` in a punctured disc of radius `r` about `a`, and
  holomorphic in `ε` there; the punctured disc does not depend on `p`, so no pole can reach `a`;
* `F p` is meromorphic at `a` of order at least `k`, for one `k` for all `p ∈ U`.

One circle then computes the Laurent coefficients of every `F p`, and they can be differentiated
under the integral sign. If `U` is open, `r > 0` and the values lie in a complex Banach space, the
parameter derivative of a family is again a family of this kind, with the same `r`, `k` and `U` and
one degree of smoothness less (`IsMeromorphicFamilyOn.fderiv`), so the statements can be iterated.
Families with the same `r` and `U` are closed under sums and products and, for `U` open and `r > 0`,
under taking the pole part.

A family takes values in a complex normed space `G`, so that the parameter derivative, a function
valued in `E →L[ℝ] G`, is one too. The statements about pole parts are for `G = ℂ`. There the germ
of `F p` at `a` is `meromorphicGermOf (F p) a`, defined for every `p`, and the pole part of `F p` is
the principal part of this germ, as a polynomial in `(z - a)⁻¹`, or the pole part of its Laurent
expansion.

The expansion and the principal part are Tau Ceti's: `TauCeti.meromorphicGerms.laurentSeries` is the
Laurent expansion of a germ and `TauCeti.meromorphicGerms.principalPart` its principal part, whose
degree is bounded by the order of the pole
(`TauCeti.meromorphicGerms.natDegree_principalPart_mk_le`) and which leaves an analytic remainder
(`TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart`). The smoothness and
the derivatives of single coefficients, which need no common bound `k`, are in
`EpsilonEridani.Mathematics.Analysis.Complex.Laurent.Parameter`.

## Main definitions

* `EpsilonEridani.IsMeromorphicFamilyOn`: a `C^m` family of functions meromorphic at `a`.

## Main statements

* `EpsilonEridani.isMeromorphicFamilyOn_of_contDiffOn`: a `C^m` function of the parameter alone is
  such a family, of order at least `0`.
* `EpsilonEridani.isMeromorphicFamilyOn_zpow_smul`: for `r > 0` and values in a Banach space,
  `(z - a) ^ k • H p z` is such a family when `H` is `C^m` on the product of `U` and the punctured
  disc, and holomorphic in `z` on the full disc.
* `EpsilonEridani.IsMeromorphicFamilyOn.add`, `EpsilonEridani.IsMeromorphicFamilyOn.smul` and
  `EpsilonEridani.IsMeromorphicFamilyOn.continuousLinearMap_comp`: sums, products and images under a
  continuous linear map.
* `EpsilonEridani.IsMeromorphicFamilyOn.fderiv`: for `U` open, `r > 0` and values in a Banach space,
  the parameter derivative of a family is a family.

In the remaining statements `r > 0`. Those on closure and smoothness are for `U` open, and those on
the derivative at `p` are for `U` a neighbourhood of `p`.

* `EpsilonEridani.IsMeromorphicFamilyOn.eval_principalPart_inv_sub` and
  `EpsilonEridani.IsMeromorphicFamilyOn.sub_eval_principalPart_inv_sub`: the pole part of a family
  is a family, and the family minus its pole part is one of order at least `0`.
* `EpsilonEridani.IsMeromorphicFamilyOn.contDiffOn_uncurry_eval_principalPart`: the value at `w` of
  the principal part is jointly `C^m` in the parameter and `w`.
* `EpsilonEridani.IsMeromorphicFamilyOn.contDiffOn_coeff_polePart`: the coefficients of the pole
  part of the Laurent expansion are `C^m` in the parameter.
* `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_coeff_polePart_apply` and
  `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_eval_principalPart_apply`: the pole part commutes
  with differentiation in the parameter, for the formal Laurent series and for the polynomial in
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

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {F F₁ F₂ : E → ℂ → G} {a : ℂ} {r : ℝ≥0∞} {k : ℤ} {U : Set E} {p : E}

/-- `IsMeromorphicFamilyOn m F a r k U` says that `F p`, for `p ∈ U`, is a **`C^m` family of
functions meromorphic at `a`**: it is jointly `C^m` in `p ∈ U` and `z` in the punctured disc of
radius `r` about `a`, it is holomorphic in `z` there, and it is meromorphic at `a` of order at least
`k`. The radius `r` and the bound `k` are the same for all `p ∈ U`. -/
@[mk_iff]
structure IsMeromorphicFamilyOn (m : WithTop ℕ∞) (F : E → ℂ → G) (a : ℂ) (r : ℝ≥0∞) (k : ℤ)
    (U : Set E) : Prop where
  /-- The family is jointly `C^m` on the product of `U` and the punctured disc. -/
  contDiffOn : ContDiffOn ℝ m F.uncurry (U ×ˢ (eball a r \ {a}))
  /-- Each member is holomorphic on the punctured disc. -/
  differentiableOn : ∀ p ∈ U, DifferentiableOn ℂ (F p) (eball a r \ {a})
  /-- Each member is meromorphic at the centre. -/
  meromorphicAt : ∀ p ∈ U, MeromorphicAt (F p) a
  /-- The order of the pole is bounded uniformly on `U`. -/
  le_meromorphicOrderAt : ∀ p ∈ U, (k : WithTop ℤ) ≤ meromorphicOrderAt (F p) a

/-- **Families with an explicit pole.** Let `r > 0`, and let `H` take values in a complex Banach
space. If `H` is jointly `C^m` on the product of `U` and the punctured disc of radius `r` about `a`,
and holomorphic in `z` on the full disc, then `(z - a) ^ k • H p z` is a `C^m` family of functions
meromorphic at `a` of order at least `k`. -/
theorem isMeromorphicFamilyOn_zpow_smul [CompleteSpace G] {m : WithTop ℕ∞} {H : E → ℂ → G}
    (hr : 0 < r) (hH : ContDiffOn ℝ m H.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ p ∈ U, DifferentiableOn ℂ (H p) (eball a r)) (k : ℤ) :
    IsMeromorphicFamilyOn m (fun p z ↦ (z - a) ^ k • H p z) a r k U := by
  have hmer (p : E) (hp : p ∈ U) :=
    (meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt (k := k)).2
      ⟨H p, (hol p hp).analyticAt (eball_mem_nhds a hr), .rfl⟩
  exact ⟨hH.sub_zpow_smul (fun x hx ↦ hx.2.2) k,
    fun p hp ↦ ((hol p hp).mono sdiff_subset).sub_zpow_smul (fun ha ↦ ha.2 rfl) k,
    fun p hp ↦ (hmer p hp).1, fun p hp ↦ (hmer p hp).2⟩

/-- A `C^m` function of the parameter alone is a family, with no pole. -/
theorem isMeromorphicFamilyOn_of_contDiffOn {m : WithTop ℕ∞} {c : E → G}
    (hc : ContDiffOn ℝ m c U) : IsMeromorphicFamilyOn m (fun p _ ↦ c p) a r 0 U :=
  ⟨hc.comp contDiffOn_fst mapsTo_fst_prod, fun p _ ↦ differentiableOn_const (c p),
    fun p _ ↦ .const (c p) a,
    fun _ _ ↦ analyticAt_const.meromorphicOrderAt_nonneg⟩

/-- The zero function is a family, for every bound on the order. -/
theorem isMeromorphicFamilyOn_zero {m : WithTop ℕ∞} (k : ℤ) :
    IsMeromorphicFamilyOn m (fun (_ : E) (_ : ℂ) ↦ (0 : G)) a r k U :=
  ⟨contDiffOn_const, fun _ _ ↦ differentiableOn_const 0, fun _ _ ↦ .const 0 a,
    fun _ _ ↦ le_top.trans_eq (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ ↦ rfl)).symm⟩

namespace IsMeromorphicFamilyOn

/-- A family remains one with less smoothness, on a smaller punctured disc, with a smaller bound on
the order, and on a smaller set of parameters. -/
theorem mono {m n : WithTop ℕ∞} {s : ℝ≥0∞} {j : ℤ} {V : Set E}
    (h : IsMeromorphicFamilyOn n F a r k U) (hmn : m ≤ n) (hsr : s ≤ r) (hjk : j ≤ k)
    (hVU : V ⊆ U) : IsMeromorphicFamilyOn m F a s j V := by
  have hD : eball a s \ {a} ⊆ eball a r \ {a} := sdiff_subset_sdiff_left (eball_subset_eball hsr)
  exact ⟨(h.contDiffOn.of_le hmn).mono (prod_mono hVU hD),
    fun p hp ↦ (h.differentiableOn p (hVU hp)).mono hD, fun p hp ↦ h.meromorphicAt p (hVU hp),
    fun p hp ↦ (WithTop.coe_le_coe.2 hjk).trans (h.le_meromorphicOrderAt p (hVU hp))⟩

section Algebra

variable {m : WithTop ℕ∞}

/-- If `r > 0`, being a family of functions meromorphic at `a` depends only on the values for `p ∈
U` and `z` in the punctured disc of radius `r`. -/
theorem congr (h : IsMeromorphicFamilyOn m F₁ a r k U) (hr : 0 < r)
    (hF : ∀ p ∈ U, EqOn (F₂ p) (F₁ p) (eball a r \ {a})) : IsMeromorphicFamilyOn m F₂ a r k U := by
  have heq (p : E) (hp : p ∈ U) : F₁ p =ᶠ[𝓝[≠] a] F₂ p := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (eball_mem_nhds a hr) {a}] with z hz
    exact (hF p hp hz).symm
  exact ⟨h.contDiffOn.congr fun x hx ↦ hF x.1 hx.1 hx.2,
    fun p hp ↦ (h.differentiableOn p hp).congr (hF p hp),
    fun p hp ↦ (h.meromorphicAt p hp).congr (heq p hp),
    fun p hp ↦ (h.le_meromorphicOrderAt p hp).trans_eq (meromorphicOrderAt_congr (heq p hp))⟩

/-- The sum of two families is a family. -/
theorem add (h₁ : IsMeromorphicFamilyOn m F₁ a r k U) (h₂ : IsMeromorphicFamilyOn m F₂ a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ F₁ p z + F₂ p z) a r k U :=
  ⟨h₁.contDiffOn.add h₂.contDiffOn,
    fun p hp ↦ (h₁.differentiableOn p hp).add (h₂.differentiableOn p hp),
    fun p hp ↦ (h₁.meromorphicAt p hp).add (h₂.meromorphicAt p hp),
    fun p hp ↦ (le_min (h₁.le_meromorphicOrderAt p hp) (h₂.le_meromorphicOrderAt p hp)).trans
      (meromorphicOrderAt_add (h₁.meromorphicAt p hp) (h₂.meromorphicAt p hp))⟩

/-- A finite sum of families is a family. -/
theorem sum {ι : Type*} {s : Finset ι} {F : ι → E → ℂ → G}
    (h : ∀ i ∈ s, IsMeromorphicFamilyOn m (F i) a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ ∑ i ∈ s, F i p z) a r k U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isMeromorphicFamilyOn_zero k
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The product of a scalar family and a family is a family, and the bounds on the orders add. -/
theorem smul {f : E → ℂ → ℂ} {k₁ k₂ : ℤ} (hf : IsMeromorphicFamilyOn m f a r k₁ U)
    (hF : IsMeromorphicFamilyOn m F a r k₂ U) :
    IsMeromorphicFamilyOn m (fun p z ↦ f p z • F p z) a r (k₁ + k₂) U := by
  refine ⟨hf.contDiffOn.smul hF.contDiffOn,
    fun p hp ↦ (hf.differentiableOn p hp).smul (hF.differentiableOn p hp),
    fun p hp ↦ (hf.meromorphicAt p hp).smul (hF.meromorphicAt p hp), fun p hp ↦ ?_⟩
  rw [fun_meromorphicOrderAt_smul (hf.meromorphicAt p hp) (hF.meromorphicAt p hp), WithTop.coe_add]
  exact add_le_add (hf.le_meromorphicOrderAt p hp) (hF.le_meromorphicOrderAt p hp)

/-- The product of two scalar families is a family, and the bounds on the orders add. -/
theorem mul {f g : E → ℂ → ℂ} {k₁ k₂ : ℤ} (hf : IsMeromorphicFamilyOn m f a r k₁ U)
    (hg : IsMeromorphicFamilyOn m g a r k₂ U) :
    IsMeromorphicFamilyOn m (fun p z ↦ f p z * g p z) a r (k₁ + k₂) U := by
  simpa only [smul_eq_mul] using hf.smul hg

/-- A finite product of scalar families is a family, and the bounds on the orders add. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → E → ℂ → ℂ} {k : ι → ℤ}
    (h : ∀ i ∈ s, IsMeromorphicFamilyOn m (f i) a r (k i) U) :
    IsMeromorphicFamilyOn m (fun p z ↦ ∏ i ∈ s, f i p z) a r (∑ i ∈ s, k i) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using
      isMeromorphicFamilyOn_of_contDiffOn contDiffOn_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A continuous linear map sends a family to a family. -/
theorem continuousLinearMap_comp {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (L : G →L[ℂ] G') (h : IsMeromorphicFamilyOn m F a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ L (F p z)) a r k U := by
  have hmer (p : E) (hp : p ∈ U) : MeromorphicAt (fun z ↦ L (F p z)) a ∧
      (k : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ L (F p z)) a := by
    obtain ⟨g, hg, hFg⟩ := meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt.1
      ⟨h.meromorphicAt p hp, h.le_meromorphicOrderAt p hp⟩
    exact meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt.2
      ⟨fun z ↦ L (g z), (L.analyticAt _).comp hg,
        hFg.mono fun z hz ↦ by simp only [hz, map_smul]⟩
  have hL : ContDiff ℝ m L := by
    simpa only [ContinuousLinearMap.coe_restrictScalars'] using (L.restrictScalars ℝ).contDiff
  exact ⟨hL.comp_contDiffOn h.contDiffOn,
    fun p hp ↦ L.differentiable.comp_differentiableOn (h.differentiableOn p hp),
    fun p hp ↦ (hmer p hp).1, fun p hp ↦ (hmer p hp).2⟩

/-- A constant multiple of a family is a family. -/
theorem const_smul (h : IsMeromorphicFamilyOn m F a r k U) (c : ℂ) :
    IsMeromorphicFamilyOn m (fun p z ↦ c • F p z) a r k U := by
  simpa only [smul_apply, ContinuousLinearMap.id_apply] using
    h.continuousLinearMap_comp (c • ContinuousLinearMap.id ℂ G)

/-- The negative of a family is a family. -/
theorem neg (h : IsMeromorphicFamilyOn m F a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ -F p z) a r k U := by
  simpa only [neg_smul, one_smul] using h.const_smul (-1)

/-- The difference of two families is a family. -/
theorem sub (h₁ : IsMeromorphicFamilyOn m F₁ a r k U) (h₂ : IsMeromorphicFamilyOn m F₂ a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ F₁ p z - F₂ p z) a r k U := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end Algebra

/-- **Closure under differentiation.** Let `U` be open and `r > 0`. The parameter derivative of a
`C^(m+1)` family of functions meromorphic at `a`, with values in a complex Banach space, is a `C^m`
family, on the same punctured disc and with the same bound on the order. In particular it is
meromorphic at `a`. -/
theorem fderiv [CompleteSpace G] {m : WithTop ℕ∞} (h : IsMeromorphicFamilyOn (m + 1) F a r k U)
    (hU : IsOpen U) (hr : 0 < r) :
    IsMeromorphicFamilyOn m (fun p z ↦ _root_.fderiv ℝ (fun q ↦ F q z) p) a r k U := by
  have h1 : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})) := h.contDiffOn.of_le le_add_self
  have hd (z : ℂ) (hz : z ∈ eball a r \ {a}) := h1.differentiableOn_uncurry_right hz
  have h' := h1.continuousOn_fderiv_uncurry hU
  have hol (p : E) (hp : p ∈ U) := differentiableOn_fderiv_of_continuousOn_fderiv
    (hU.mem_nhds hp) (isOpen_eball.sdiff isClosed_singleton) h1.continuousOn hd h'
      h.differentiableOn
  obtain ⟨ρ, hρ, hρr, hsphere⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  have hmer (p : E) (hp : p ∈ U) :=
    ((hol p hp).meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero hρ
      hρr k).2 fun n hn ↦ by
      have hzero : (fun q ↦ circleLaurentCoeff (F q) a ρ n) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ((h.differentiableOn q hq
          ).meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero hρ hρr k).1
            ⟨h.meromorphicAt q hq, h.le_meromorphicOrderAt q hq⟩ n hn
      rw [← (hasFDerivAt_circleLaurentCoeff_of_continuousOn_fderiv (hU.mem_nhds hp) hρ
        (h1.continuousOn.mono (prod_mono_right hsphere)) (fun z hz ↦ hd z (hsphere hz))
        (h'.mono (prod_mono_right hsphere)) n).fderiv, hzero.fderiv_eq, fderiv_const_apply]
  exact ⟨h.contDiffOn.fderiv_left hU, hol, fun p hp ↦ (hmer p hp).1, fun p hp ↦ (hmer p hp).2⟩

/-- Let `U` be open and `r > 0`. The derivative in the direction `v` of a `C^(m+1)` family of
functions meromorphic at `a`, with values in a complex Banach space, is a `C^m` family, on the same
punctured disc and with the same bound on the order. -/
theorem fderiv_apply [CompleteSpace G] {m : WithTop ℕ∞}
    (h : IsMeromorphicFamilyOn (m + 1) F a r k U) (hU : IsOpen U) (hr : 0 < r) (v : E) :
    IsMeromorphicFamilyOn m (fun p z ↦ _root_.fderiv ℝ (fun q ↦ F q z) p v) a r k U := by
  -- Evaluation at `v` is linear over `ℂ`.
  let evalAt : (E →L[ℝ] G) →L[ℂ] G :=
    { toFun := fun L ↦ L v
      map_add' := fun L₁ L₂ ↦ add_apply L₁ L₂ v
      map_smul' := fun c L ↦ smul_apply L c v
      cont := (ContinuousLinearMap.apply ℝ G v).continuous }
  have hevalAt (L : E →L[ℝ] G) : evalAt L = L v := rfl
  simpa only [hevalAt] using (h.fderiv hU hr).continuousLinearMap_comp evalAt

section Germ

variable {F : E → ℂ → ℂ}

/-- The degree of the principal part of a member of the family is bounded uniformly on `U`. -/
private theorem natDegree_principalPart_le {m : WithTop ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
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

/-- Let `U` be open and `r > 0`. The value at `w` of the principal part of a `C^m` family is jointly
`C^m` in the parameter `q ∈ U` and in `w`. -/
theorem contDiffOn_uncurry_eval_principalPart {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) :
    ContDiffOn ℝ m (Function.uncurry fun q w ↦ (principalPart (meromorphicGermOf (F q) a)).eval w)
      (U ×ˢ univ) :=
  (ContDiffOn.sum fun i _ ↦ (contDiffOn_snd.pow i).smul
    ((h.contDiffOn.parametric_coeff_principalPart h.differentiableOn hU hr
      (fun q hq ↦ coe_meromorphicGermOf (h.meromorphicAt q hq)) i).comp contDiffOn_fst
        mapsTo_fst_prod)).congr fun x hx ↦ h.eval_principalPart_eq_sum hx.1 x.2

/-- Let `U` be open and `r > 0`. The coefficients of the pole part of a `C^m` family, as a formal
Laurent series, are `C^m` functions of the parameter `q ∈ U`. -/
theorem contDiffOn_coeff_polePart {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U) (hU : IsOpen U)
    (hr : 0 < r) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦
      (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n) U :=
  h.contDiffOn.parametric_coeff_polePart h.differentiableOn hU hr
    (fun q hq ↦ coe_meromorphicGermOf (h.meromorphicAt q hq)) n

/-- **Minimal subtraction commutes with differentiation in a parameter**, for formal Laurent series.
Let `U` be a neighbourhood of `p` and `r > 0`. The coefficients of the pole part of a `C¹` family
have as derivatives at `p` in the direction `v` the coefficients of the pole part of the derivative
of the family at `p` in the direction `v`. -/
theorem fderiv_coeff_polePart_apply (h : IsMeromorphicFamilyOn 1 F a r k U) (hU : U ∈ 𝓝 p)
    (hr : 0 < r) (v : E) (n : ℤ) :
    _root_.fderiv ℝ (fun q ↦
        (LaurentSeries.polePart ℂ (laurentSeries a (meromorphicGermOf (F q) a))).coeff n) p v =
      (LaurentSeries.polePart ℂ (laurentSeries a
        (meromorphicGermOf (fun z ↦ _root_.fderiv ℝ (fun q ↦ F q z) p v) a))).coeff n := by
  have h' := (h.mono (m := 0 + 1) (by simp) le_rfl le_rfl interior_subset).fderiv_apply
    isOpen_interior hr v
  exact h.contDiffOn.fderiv_coeff_polePart_apply h.differentiableOn hU hr
    (fun q hq ↦ coe_meromorphicGermOf (h.meromorphicAt q hq))
    (coe_meromorphicGermOf (h'.meromorphicAt p (mem_interior_iff_mem_nhds.2 hU))) n

/-- **Minimal subtraction commutes with differentiation in a parameter**, for functions. Let `U` be
a neighbourhood of `p` and `r > 0`. The derivative at `p` in the direction `v` of the value at `w`
of the principal part of a `C¹` family is the value at `w` of the principal part of the derivative
of the family at `p` in the direction `v`. For `w = (z - a)⁻¹` both sides are pole parts, as
functions of `z`. -/
theorem fderiv_eval_principalPart_apply (h : IsMeromorphicFamilyOn 1 F a r k U) (hU : U ∈ 𝓝 p)
    (hr : 0 < r) (v : E) (w : ℂ) :
    _root_.fderiv ℝ (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).eval w) p v =
      (principalPart
        (meromorphicGermOf (fun z ↦ _root_.fderiv ℝ (fun q ↦ F q z) p v) a)).eval w := by
  have hp : p ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hV := h.mono (m := 0 + 1) (by simp) le_rfl le_rfl interior_subset
  have h' := hV.fderiv_apply isOpen_interior hr v
  have hφ (q : E) (hq : q ∈ U) := coe_meromorphicGermOf (h.meromorphicAt q hq)
  have hcoeff (i : ℕ) : HasFDerivAt (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i)
      (_root_.fderiv ℝ (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).coeff i) p) p :=
    (((h.contDiffOn.mono (prod_mono_left interior_subset)).parametric_coeff_principalPart (m := 1)
      (fun q hq ↦ h.differentiableOn q (interior_subset hq)) isOpen_interior hr
      (fun q hq ↦ hφ q (interior_subset hq)) i).contDiffAt
        (isOpen_interior.mem_nhds hp)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hsum : (fun q ↦ (principalPart (meromorphicGermOf (F q) a)).eval w) =ᶠ[𝓝 p] fun q ↦
      ∑ i ∈ Finset.range ((-k).toNat + 1),
        w ^ i • (principalPart (meromorphicGermOf (F q) a)).coeff i := by
    filter_upwards [hU] with q hq using h.eval_principalPart_eq_sum hq w
  rw [((HasFDerivAt.fun_sum fun i _ ↦ (hcoeff i).const_smul (w ^ i)).congr_of_eventuallyEq
    hsum).fderiv, h'.eval_principalPart_eq_sum hp w]
  simp only [sum_apply, smul_apply, h.contDiffOn.fderiv_coeff_principalPart_apply
    h.differentiableOn hU hr hφ (coe_meromorphicGermOf (h'.meromorphicAt p hp))]

/-- **Closure under the pole part.** Let `U` be open and `r > 0`. The pole part of a `C^m` family,
as a function of `p` and `z`, is a `C^m` family on the same punctured disc and with the same bound
on the order. -/
theorem eval_principalPart_inv_sub {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U) (hU : IsOpen U)
    (hr : 0 < r) :
    IsMeromorphicFamilyOn m
      (fun p z ↦ (principalPart (meromorphicGermOf (F p) a)).eval (z - a)⁻¹) a r k U := by
  have hne : ∀ x ∈ U ×ˢ (eball a r \ {a}), x.2 - a ≠ 0 := fun x hx ↦ sub_ne_zero.2 hx.2.2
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

/-- **The subtracted family has no pole.** Let `U` be open and `r > 0`. A `C^m` family minus its
pole part is a `C^m` family on the same punctured disc, of order at least `0`. -/
theorem sub_eval_principalPart_inv_sub {m : ℕ∞} (h : IsMeromorphicFamilyOn m F a r k U)
    (hU : IsOpen U) (hr : 0 < r) :
    IsMeromorphicFamilyOn m
      (fun p z ↦ F p z - (principalPart (meromorphicGermOf (F p) a)).eval (z - a)⁻¹) a r 0 U := by
  have hsub := h.sub (h.eval_principalPart_inv_sub hU hr)
  refine ⟨hsub.contDiffOn, hsub.differentiableOn, hsub.meromorphicAt, fun p hp ↦ ?_⟩
  obtain ⟨g, hg, hFg⟩ := (h.meromorphicAt p hp).exists_analyticAt_sub_eval_principalPart_inv_sub
  exact hg.meromorphicOrderAt_nonneg.trans_eq (meromorphicOrderAt_congr hFg).symm

end Germ

end IsMeromorphicFamilyOn

end EpsilonEridani
