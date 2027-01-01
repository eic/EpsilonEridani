/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ZPowExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.ZPowExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.CircleParameter
import EpsilonEridani.Mathematics.Analysis.Complex.Laurent.ExpansionExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.Parameter.Deriv
import EpsilonEridani.Mathematics.Analysis.Meromorphic.OrderExtensions
import EpsilonEridani.Mathematics.Topology.Algebra.Module.Spaces.ContinuousLinearMapExtensions
import EpsilonEridani.Mathematics.Topology.MetricSpace.EBallExtensions
import TauCeti.Analysis.Meromorphic.Order

/-!
# Smooth families of meromorphic functions

A dimensionally regularised Feynman integral is a function `F p ε` of the external momenta and
masses `p` and of the regulator `ε`, meromorphic at `ε = 0`. This file defines the families of
functions meromorphic at a point `a` that depend smoothly on a parameter `p`, in a sense that is
uniform in `p`, and proves their closure under the algebraic operations and under differentiation in
the parameter.

`IsMeromorphicFamilyOn m F a r k U` says that

* `F` is jointly `C^m` for `p ∈ U` and `ε` in a punctured disc of radius `r` about `a`, and
  holomorphic in `ε` there; the punctured disc does not depend on `p`, so no pole can reach `a`;
* `F p` is meromorphic at `a` of order at least `k`, for one `k` for all `p ∈ U`.

If `r > 0` and the values lie in a complex Banach space, one circle in the punctured disc computes
the Laurent coefficients of every `F p` with `p ∈ U`; for complex-valued families this is
`EpsilonEridani.coeff_laurentSeries_eq_circleLaurentCoeff`. If moreover `U` is open, the parameter
derivative of a `C^(m+1)` family is a `C^m` family with the same `r`, `k` and `U`
(`IsMeromorphicFamilyOn.fderiv_left`), so a family can be differentiated as often as its smoothness
allows. Families with the same `r` and `U` are closed under sums and products.

A family takes values in a complex normed space `G`, so that the parameter derivative, a function
valued in `E →L[ℝ] G`, is one too. The pole part of a complex-valued family is treated in
`EpsilonEridani.Mathematics.Analysis.Meromorphic.Family.PolePart`.

## Main definitions

* `EpsilonEridani.IsMeromorphicFamilyOn`: a `C^m` family of functions meromorphic at `a`.

## Main statements

* `ContDiffOn.isMeromorphicFamilyOn_const_right`: a `C^m` function of the parameter alone is such a
  family, of order at least `0`.
* `DifferentiableOn.isMeromorphicFamilyOn_const_left`: a function of `z` alone, with values in a
  complex Banach space, holomorphic on the punctured disc and meromorphic at `a`, is such a
  family.
* `ContDiffOn.isMeromorphicFamilyOn_zpow_smul`: `(z - a) ^ k • H p z` is such a family when `H` is
  `C^m` on the product of `U` and the punctured disc, and holomorphic in `z` on the punctured disc
  and analytic at `a`.
* `EpsilonEridani.IsMeromorphicFamilyOn.add`, `EpsilonEridani.IsMeromorphicFamilyOn.smul` and
  `EpsilonEridani.IsMeromorphicFamilyOn.continuousLinearMap_comp`: sums, products and images under a
  continuous linear map.
* `EpsilonEridani.IsMeromorphicFamilyOn.comp_right`: the pullback along a `C^m` map of the
  parameters.
* `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_left` and
  `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_left_apply`: for `U` open, `r > 0` and values in a
  Banach space, the parameter derivative of a `C^(m+1)` family, and its value in one direction, are
  `C^m` families.
* `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_left_interior` and
  `EpsilonEridani.IsMeromorphicFamilyOn.fderiv_left_apply_interior`: the same on the interior of
  `U`, without assuming `U` open.
-/

public section

open Filter Metric Set TauCeti Topology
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

/-- **Families with an explicit pole.** If `H` is jointly `C^m` on the product of `U` and the
punctured disc of radius `r` about `a`, holomorphic in `z` there, and analytic in `z` at `a`, then
`(z - a) ^ k • H p z` is a `C^m` family of functions meromorphic at `a` of order at least `k`. -/
theorem _root_.ContDiffOn.isMeromorphicFamilyOn_zpow_smul {m : WithTop ℕ∞} {H : E → ℂ → G}
    (hH : ContDiffOn ℝ m H.uncurry (U ×ˢ (eball a r \ {a})))
    (hol : ∀ p ∈ U, DifferentiableOn ℂ (H p) (eball a r \ {a}))
    (han : ∀ p ∈ U, AnalyticAt ℂ (H p) a) (k : ℤ) :
    IsMeromorphicFamilyOn m (fun p z ↦ (z - a) ^ k • H p z) a r k U := by
  have hmer (p : E) (hp : p ∈ U) :=
    (meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt (k := k)).2
      ⟨H p, han p hp, .rfl⟩
  exact ⟨hH.sub_zpow_smul (.inl fun x hx ↦ hx.2.2),
    fun p hp ↦ (hol p hp).sub_zpow_smul (.inl fun ha ↦ ha.2 rfl),
    fun p hp ↦ (hmer p hp).1, fun p hp ↦ (hmer p hp).2⟩

/-- A `C^m` function of the parameter alone is a family, with no pole. -/
theorem _root_.ContDiffOn.isMeromorphicFamilyOn_const_right {m : WithTop ℕ∞} {c : E → G}
    (hc : ContDiffOn ℝ m c U) : IsMeromorphicFamilyOn m (fun p _ ↦ c p) a r 0 U :=
  ⟨hc.comp contDiffOn_fst mapsTo_fst_prod, fun p _ ↦ differentiableOn_const (c p),
    fun p _ ↦ .const (c p) a,
    fun _ _ ↦ analyticAt_const.meromorphicOrderAt_nonneg⟩

/-- A function of `z` alone, with values in a complex Banach space, is a family if it is holomorphic
on the punctured disc and meromorphic at `a` of order at least `k`. Examples are the factors of a
dimensionally regularised integral that depend only on the regulator. -/
theorem _root_.DifferentiableOn.isMeromorphicFamilyOn_const_left [CompleteSpace G]
    {m : WithTop ℕ∞} {g : ℂ → G} (hg : DifferentiableOn ℂ g (eball a r \ {a}))
    (hmer : MeromorphicAt g a) (hk : (k : WithTop ℤ) ≤ meromorphicOrderAt g a) :
    IsMeromorphicFamilyOn m (fun (_ : E) z ↦ g z) a r k U :=
  ⟨((hg.contDiffOn (isOpen_eball.sdiff isClosed_singleton)).restrict_scalars ℝ).comp
      contDiffOn_snd mapsTo_snd_prod,
    fun _ _ ↦ hg, fun _ _ ↦ hmer, fun _ _ ↦ hk⟩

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

/-- **Change of parameter.** The pullback of a family along a `C^m` map `g` of the parameters is a
family, on every set that `g` maps into `U`. For example, a family in the momenta and masses of a
subgraph is one in those of the whole graph. -/
theorem comp_right {m : WithTop ℕ∞} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {V : Set E'} {g : E' → E} (h : IsMeromorphicFamilyOn m F a r k U) (hg : ContDiffOn ℝ m g V)
    (hgU : MapsTo g V U) : IsMeromorphicFamilyOn m (fun q z ↦ F (g q) z) a r k V :=
  ⟨h.contDiffOn.comp ((hg.comp contDiffOn_fst mapsTo_fst_prod).prodMk contDiffOn_snd)
      fun _ hx ↦ ⟨hgU hx.1, hx.2⟩,
    fun q hq ↦ h.differentiableOn (g q) (hgU hq), fun q hq ↦ h.meromorphicAt (g q) (hgU hq),
    fun q hq ↦ h.le_meromorphicOrderAt (g q) (hgU hq)⟩

/-- A family is jointly `C^m` on the product of `U` and every circle of radius `0 < ρ < r` about
`a`. -/
theorem contDiffOn_sphere {m : WithTop ℕ∞} {ρ : ℝ} (h : IsMeromorphicFamilyOn m F a r k U)
    (hρ : 0 < ρ) (hρr : ENNReal.ofReal ρ < r) : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a |ρ|) :=
  h.contDiffOn.mono (prod_mono_right (sphere_abs_subset_eball_sdiff_singleton a hρ hρr))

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

/-- The sum of two families is a family, and its order is at least the smaller of the two bounds. -/
theorem add {k₁ k₂ : ℤ} (h₁ : IsMeromorphicFamilyOn m F₁ a r k₁ U)
    (h₂ : IsMeromorphicFamilyOn m F₂ a r k₂ U) :
    IsMeromorphicFamilyOn m (fun p z ↦ F₁ p z + F₂ p z) a r (min k₁ k₂) U :=
  ⟨h₁.contDiffOn.add h₂.contDiffOn,
    fun p hp ↦ (h₁.differentiableOn p hp).add (h₂.differentiableOn p hp),
    fun p hp ↦ (h₁.meromorphicAt p hp).add (h₂.meromorphicAt p hp),
    fun p hp ↦ (WithTop.coe_min k₁ k₂).trans_le <|
      (min_le_min (h₁.le_meromorphicOrderAt p hp) (h₂.le_meromorphicOrderAt p hp)).trans
        (meromorphicOrderAt_add (h₁.meromorphicAt p hp) (h₂.meromorphicAt p hp))⟩

/-- A finite sum of families is a family, for every common lower bound `k` of the bounds on their
orders. -/
theorem sum {ι : Type*} {s : Finset ι} {F : ι → E → ℂ → G} {k' : ι → ℤ}
    (h : ∀ i ∈ s, IsMeromorphicFamilyOn m (F i) a r (k' i) U) (hk : ∀ i ∈ s, k ≤ k' i) :
    IsMeromorphicFamilyOn m (fun p z ↦ ∑ i ∈ s, F i p z) a r k U where
  contDiffOn := .sum fun i hi ↦ (h i hi).contDiffOn
  differentiableOn p hp := .fun_sum fun i hi ↦ (h i hi).differentiableOn p hp
  meromorphicAt p hp := .fun_sum fun i hi ↦ (h i hi).meromorphicAt p hp
  le_meromorphicOrderAt p hp := by
    simpa only [Finset.sum_fn] using le_meromorphicOrderAt_sum
      (fun i hi ↦ (h i hi).meromorphicAt p hp) fun i hi ↦
        (WithTop.coe_le_coe.2 (hk i hi)).trans ((h i hi).le_meromorphicOrderAt p hp)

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
    IsMeromorphicFamilyOn m (fun p z ↦ ∏ i ∈ s, f i p z) a r (∑ i ∈ s, k i) U where
  contDiffOn := contDiffOn_prod fun i hi ↦ (h i hi).contDiffOn
  differentiableOn p hp := .fun_finsetProd fun i hi ↦ (h i hi).differentiableOn p hp
  meromorphicAt p hp := .fun_prod fun i hi ↦ (h i hi).meromorphicAt p hp
  le_meromorphicOrderAt p hp := by
    rw [meromorphicOrderAt_fun_prod fun i hi ↦ (h i hi).meromorphicAt p hp, WithTop.coe_sum]
    exact Finset.sum_le_sum fun i hi ↦ (h i hi).le_meromorphicOrderAt p hp

/-- A continuous linear map sends a family to a family. -/
theorem continuousLinearMap_comp {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (L : G →L[ℂ] G') (h : IsMeromorphicFamilyOn m F a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ L (F p z)) a r k U := by
  have hL : ContDiff ℝ m L := by
    simpa only [ContinuousLinearMap.coe_restrictScalars'] using (L.restrictScalars ℝ).contDiff
  exact ⟨hL.comp_contDiffOn h.contDiffOn,
    fun p hp ↦ L.differentiable.comp_differentiableOn (h.differentiableOn p hp),
    fun p hp ↦ L.meromorphicAt_comp (h.meromorphicAt p hp),
    fun p hp ↦ (h.le_meromorphicOrderAt p hp).trans
      (L.le_meromorphicOrderAt_comp (h.meromorphicAt p hp))⟩

/-- A constant multiple of a family is a family. -/
theorem const_smul (h : IsMeromorphicFamilyOn m F a r k U) (c : ℂ) :
    IsMeromorphicFamilyOn m (fun p z ↦ c • F p z) a r k U := by
  simpa only [smul_apply, ContinuousLinearMap.id_apply] using
    h.continuousLinearMap_comp (c • ContinuousLinearMap.id ℂ G)

/-- The negative of a family is a family. -/
theorem neg (h : IsMeromorphicFamilyOn m F a r k U) :
    IsMeromorphicFamilyOn m (fun p z ↦ -F p z) a r k U := by
  simpa only [neg_smul, one_smul] using h.const_smul (-1)

/-- The difference of two families is a family, and its order is at least the smaller of the two
bounds. -/
theorem sub {k₁ k₂ : ℤ} (h₁ : IsMeromorphicFamilyOn m F₁ a r k₁ U)
    (h₂ : IsMeromorphicFamilyOn m F₂ a r k₂ U) :
    IsMeromorphicFamilyOn m (fun p z ↦ F₁ p z - F₂ p z) a r (min k₁ k₂) U := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end Algebra

/-- **Closure under differentiation.** Let `U` be open and `r > 0`. The parameter derivative of a
`C^(m+1)` family of functions meromorphic at `a`, with values in a complex Banach space, is a `C^m`
family, on the same punctured disc and with the same bound on the order. In particular it is
meromorphic at `a`. -/
theorem fderiv_left [CompleteSpace G] {m : WithTop ℕ∞} (h : IsMeromorphicFamilyOn (m + 1) F a r k U)
    (hU : IsOpen U) (hr : 0 < r) :
    IsMeromorphicFamilyOn m (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p) a r k U := by
  have h1 : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (eball a r \ {a})) := h.contDiffOn.of_le le_add_self
  have hol (p : E) (hp : p ∈ U) := differentiableOn_fderiv_slice_of_contDiffOn (hU.mem_nhds hp)
    (isOpen_eball.sdiff isClosed_singleton) h1 h.differentiableOn
  obtain ⟨ρ, hρ, hρr, hsphere⟩ := exists_sphere_subset_eball_sdiff_singleton a hr
  have hmer (p : E) (hp : p ∈ U) :=
    ((hol p hp).meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero hρ
      hρr k).2 fun n hn ↦ by
      have hzero : (fun q ↦ circleLaurentCoeff (F q) a ρ n) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ((h.differentiableOn q hq
          ).meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero hρ hρr k).1
            ⟨h.meromorphicAt q hq, h.le_meromorphicOrderAt q hq⟩ n hn
      rw [← (hasFDerivAt_circleLaurentCoeff_of_contDiffOn (hU.mem_nhds hp)
        (h1.mono (prod_mono_right hsphere)) n).fderiv, hzero.fderiv_eq, fderiv_const_apply]
  exact ⟨h.contDiffOn.fderiv_left hU, hol, fun p hp ↦ (hmer p hp).1, fun p hp ↦ (hmer p hp).2⟩

/-- Let `U` be open and `r > 0`. The derivative in the direction `v` of a `C^(m+1)` family of
functions meromorphic at `a`, with values in a complex Banach space, is a `C^m` family, on the same
punctured disc and with the same bound on the order. -/
theorem fderiv_left_apply [CompleteSpace G] {m : WithTop ℕ∞}
    (h : IsMeromorphicFamilyOn (m + 1) F a r k U) (hU : IsOpen U) (hr : 0 < r) (v : E) :
    IsMeromorphicFamilyOn m (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p v) a r k U := by
  simpa only [ContinuousLinearMap.evalCLM_apply] using
    (h.fderiv_left hU hr).continuousLinearMap_comp (ContinuousLinearMap.evalCLM ℂ v)

/-- Let `r > 0`. The parameter derivative of a `C^(m+1)` family with values in a complex Banach
space is a `C^m` family on the interior of `U`, with the same punctured disc and bound on the order.
At a point of which `U` is a neighbourhood this gives a family on a neighbourhood of the point,
without assuming `U` open. -/
theorem fderiv_left_interior [CompleteSpace G] {m : WithTop ℕ∞}
    (h : IsMeromorphicFamilyOn (m + 1) F a r k U) (hr : 0 < r) :
    IsMeromorphicFamilyOn m (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p) a r k (interior U) :=
  (h.mono le_rfl le_rfl le_rfl interior_subset).fderiv_left isOpen_interior hr

/-- The value in the direction `v` of the derivative in `fderiv_left_interior` is a `C^m` family on
the interior of `U`. -/
theorem fderiv_left_apply_interior [CompleteSpace G] {m : WithTop ℕ∞}
    (h : IsMeromorphicFamilyOn (m + 1) F a r k U) (hr : 0 < r) (v : E) :
    IsMeromorphicFamilyOn m (fun p z ↦ fderiv ℝ (fun q ↦ F q z) p v) a r k (interior U) :=
  (h.mono le_rfl le_rfl le_rfl interior_subset).fderiv_left_apply isOpen_interior hr v

end IsMeromorphicFamilyOn

end EpsilonEridani
