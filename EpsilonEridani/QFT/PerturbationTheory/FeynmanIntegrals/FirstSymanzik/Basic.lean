/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
public import EpsilonEridani.Mathematics.Matroid.BasisGeneratingPolynomial
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import EpsilonEridani.Mathematics.Algebra.BigOperators.FinprodExtensions
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.EvalExtensions
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The first Symanzik polynomial

The first Symanzik polynomial of a multigraph `G` is the polynomial in one variable `X e` for each
edge `e`
`U_G = ∑_F ∏_{e ∈ E(G) \ F} X e`,
the sum running over the spanning forests `F` of `G` (the spanning trees when `G` is connected).
It is the polynomial `U` of the Schwinger and Feynman-parameter representations of a Feynman
integral, in which `X e` is the Schwinger parameter of the propagator `e`. Its homogeneity of
degree the loop number fixes the power of the overall scale of the parameters, and its positivity
on the positive orthant makes `U ^ (-d / 2)` well defined there. External legs carry no variable,
and the polynomial is stated for the underlying `Graph`, so it depends neither on the legs nor
on an orientation of the edges.

Sums over spanning forests and products over edges are taken as `finsum` and `finprod`, so the
definition typechecks for every multigraph, but it is the first Symanzik polynomial only for
finitely many edges: with infinitely many spanning forests the `finsum` is `0`, and a complement
`E(G) \ F` with infinitely many edges contributes the `finprod` value `1`.
`symanzikU_eq_basisGeneratingPolynomial_dual` holds for every multigraph as a formal identity
between these `finsum`s; the other results assume finitely many edges. Spanning forests rather than
spanning trees enter so that a disconnected graph does not get the polynomial `0`.

## Main definitions

* `symanzikU R G`: the first Symanzik polynomial of `G`, with coefficients in `R`.

## Main results

* `symanzikU_mul_symanzikU_eq_finsum`: splitting the forest sum along an edge set `A` gives
  the product of the first Symanzik polynomials of graphs on the edges in `A` and outside `A`.
* `symanzikU_eq_basisGeneratingPolynomial_dual`: `U_G` is the basis generating polynomial of
  the dual of the cycle matroid of `G`.
* `coeff_symanzikU`: the coefficient of a monomial is `1` when its exponent is the indicator of
  the complement of a spanning forest and `0` otherwise.
* `exists_isSpanningForest_of_mem_support_symanzikU` and `mem_support_symanzikU_iff`: the
  monomials of `U_G` are those of the complements of spanning forests.
* `vars_symanzikU_subset_edgeSet`: `U_G` involves only the variables of edges of `G`.
* `symanzikU_isHomogeneous`: `U_G` is homogeneous of degree `loopNumber G`.
* `degreeOf_symanzikU_le_one`: `U_G` has degree at most one in each variable.
* `symanzikU_ne_zero` and `symanzikU_eq_one_iff`: `U_G` is non-zero, and equal to `1` exactly when
  `G` is a forest.
* `eval_symanzikU_pos`: `U_G` is positive at every point with positive edge coordinates.
* `eval_symanzikU_eq_finprod_mul_finsum_inv`: at nonzero values of the variables, `U_G` in terms of
  the products of inverse variables over spanning forests.
* `notMem_vars_symanzikU_of_isBridge`: the variable of a bridge does not occur in `U_G`.
* `X_mul_symanzikU_deleteEdges`: `X e * U_{G \ e}` as a sum over the spanning forests of
  `G \ e`.
* `symanzikU_eq_X_mul_of_isLoopAt`: the variable of a self-loop `e` divides `U_G`, with quotient
  the polynomial of `G` with `e` deleted.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §3 and §§6–7.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
-/

public section

open Set Graph Matroid MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommSemiring R] {G : Graph α β} {e : β}

variable (R) in
/-- The *first Symanzik polynomial* `∑_F ∏_{e ∈ E(G) \ F} X e` of a multigraph, the sum over its
spanning forests `F`. The sums are `finsum`s, meaningful for finitely many edges. -/
noncomputable def symanzikU (G : Graph α β) : MvPolynomial β R :=
  ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ e ∈ E(G) \ F, X e

variable (R) in
/-- The first Symanzik polynomial as the sum over spanning forests defining it. -/
theorem symanzikU_def (G : Graph α β) :
    symanzikU R G = ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ e ∈ E(G) \ F, X e := (rfl)

/-- The first Symanzik polynomial as a finite sum over the spanning forests of finite products of
edge variables. -/
theorem symanzikU_eq_sum_prod [Finite E(G)] :
    symanzikU R G = ∑ F ∈ (finite_setOf_isSpanningForest (G := G)).toFinset,
      ∏ e ∈ (E(G) \ F).toFinite.toFinset, X e := by
  rw [symanzikU_def, finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest]
  exact Finset.sum_congr rfl fun F _ => finprod_mem_eq_finite_toFinset_prod _ (E(G) \ F).toFinite

/-- **Splitting the forest sum along an edge set.** Let `G₁` and `G₂` be graphs whose edges are
those of `G` in an edge set `A` and outside it. If `P` holds exactly for the sets `T` of edges of
`G` meeting `A` in a spanning forest of `G₁` and its complement in one of `G₂`, then
`U_{G₁} * U_{G₂}` is the sum of the monomials of the complements in `E(G)` of the sets
satisfying `P`. -/
theorem symanzikU_mul_symanzikU_eq_finsum [Finite E(G)] {α₁ α₂ : Type*} {G₁ : Graph α₁ β}
    {G₂ : Graph α₂ β} {A : Set β} (h₁ : E(G₁) = E(G) ∩ A) (h₂ : E(G₂) = E(G) \ A)
    {P : Set β → Prop}
    (hP : ∀ T, P T ↔ T ⊆ E(G) ∧ G₁.IsSpanningForest (T ∩ A) ∧ G₂.IsSpanningForest (T \ A)) :
    symanzikU R G₁ * symanzikU R G₂ = ∑ᶠ T ∈ {T | P T}, ∏ᶠ e ∈ E(G) \ T, X e := by
  classical
  have : Finite E(G₁) := h₁ ▸ inferInstance
  have : Finite E(G₂) := h₂ ▸ inferInstance
  have hfin : {T | P T}.Finite :=
    (toFinite E(G)).finite_subsets.subset fun T hT => ((hP T).mp hT).1
  -- A pair of forests determines its two pieces by intersecting with `A` and its complement.
  have hparts (p : Set β × Set β) (hp : G₁.IsSpanningForest p.1 ∧ G₂.IsSpanningForest p.2) :
      (p.1 ∪ p.2) ∩ A = p.1 ∧ (p.1 ∪ p.2) \ A = p.2 := by
    have hp₁ : p.1 ⊆ E(G) ∩ A := h₁ ▸ hp.1.subset_edgeSet
    have hp₂ : p.2 ⊆ E(G) \ A := h₂ ▸ hp.2.subset_edgeSet
    have hA : Disjoint p.2 A := disjoint_of_subset_left hp₂ disjoint_sdiff_left
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr (hp₁.trans inter_subset_right), hA.inter_eq,
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty.mpr (hp₁.trans inter_subset_right), hA.sdiff_eq_left,
        empty_union]
  rw [symanzikU_def, symanzikU_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest,
    finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest, Finset.sum_mul_sum,
    ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun T => (T ∩ A, T \ A)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_product] at hT ⊢
    exact ((hP T).mp hT).2
  · intro p hp
    simp only [Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hp ⊢
    have hE : p.1 ∪ p.2 ⊆ E(G) := union_subset
      ((h₁ ▸ hp.1.subset_edgeSet).trans inter_subset_left)
      ((h₂ ▸ hp.2.subset_edgeSet).trans sdiff_subset)
    rw [hP, (hparts p hp).1, (hparts p hp).2]
    exact ⟨hE, hp⟩
  · intro T _
    exact inter_union_sdiff T A
  · intro p hp
    simp only [Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hp
    exact Prod.ext (hparts p hp).1 (hparts p hp).2
  · intro T _
    -- The complement of `T` splits into its parts inside and outside `A`.
    have hsplit : E(G) \ T = (E(G₁) \ (T ∩ A)) ∪ (E(G₂) \ (T \ A)) := by
      rw [h₁, h₂]
      ext e
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      tauto
    have hdisj : Disjoint (E(G₁) \ (T ∩ A)) (E(G₂) \ (T \ A)) := by
      rw [h₁, h₂]
      exact disjoint_left.mpr fun e he he' => he'.1.2 he.1.2
    rw [hsplit, finprod_mem_union hdisj (toFinite _) (toFinite _)]

variable (R) in
/-- **The first Symanzik polynomial as a matroid polynomial.** The first Symanzik polynomial
of `G` is the basis generating polynomial of the dual of its cycle matroid,
`∑_F ∏_{e ∈ E(G) \ F} X e` over the bases `F` of the cycle matroid. For infinitely many edges
this is a formal identity between the `finsum`s defining both sides. -/
theorem symanzikU_eq_basisGeneratingPolynomial_dual (G : Graph α β) :
    symanzikU R G = (cycleMatroid G)✶.basisGeneratingPolynomial R := by
  simp [symanzikU_def, basisGeneratingPolynomial_dual]

/-- The product of variables on the omitted edges is homogeneous of degree the number
of omitted edges. -/
theorem isHomogeneous_prod_X_sdiff [Finite E(G)] (F : Set β) :
    (∏ e ∈ (E(G) \ F).toFinite.toFinset, (X e : MvPolynomial β R)).IsHomogeneous
      (E(G) \ F).ncard := by
  rw [ncard_eq_toFinset_card _ (E(G) \ F).toFinite, Finset.card_eq_sum_ones]
  exact IsHomogeneous.prod _ _ _ fun e _ => isHomogeneous_X R e

open Classical in
/-- **The coefficients of the first Symanzik polynomial.** The coefficient of a monomial is `1`
when its exponent is the indicator of the complement `E(G) \ F` of a spanning forest `F`, and `0`
otherwise. -/
theorem coeff_symanzikU [Finite E(G)] (n : β →₀ ℕ) :
    (symanzikU R G).coeff n =
      if ∃ F, G.IsSpanningForest F ∧ ⇑n = (E(G) \ F).indicator 1 then 1 else 0 := by
  rw [symanzikU_eq_basisGeneratingPolynomial_dual, coeff_basisGeneratingPolynomial]
  refine if_congr ?_ rfl rfl
  simp only [dual_cycleMatroid_isBase_iff]
  -- The bases of the dual and the spanning forests correspond by taking complements in `E(G)`.
  refine ⟨fun ⟨B, ⟨hB, hBE⟩, hn⟩ => ⟨E(G) \ B, hB, by rwa [sdiff_sdiff_cancel_left hBE]⟩,
    fun ⟨F, hF, hn⟩ => ⟨E(G) \ F, ⟨?_, sdiff_subset⟩, hn⟩⟩
  rwa [sdiff_sdiff_cancel_left hF.subset_edgeSet]

/-- Every coefficient of the first Symanzik polynomial is `0` or `1`. -/
theorem coeff_symanzikU_eq_zero_or_eq_one [Finite E(G)] (n : β →₀ ℕ) :
    (symanzikU R G).coeff n = 0 ∨ (symanzikU R G).coeff n = 1 := by
  rw [coeff_symanzikU]
  split_ifs <;> simp

/-- The exponent of a monomial occurring in the first Symanzik polynomial is the indicator of the
complement of a spanning forest. -/
theorem exists_isSpanningForest_of_mem_support_symanzikU [Finite E(G)] {n : β →₀ ℕ}
    (hn : n ∈ (symanzikU R G).support) :
    ∃ F, G.IsSpanningForest F ∧ ⇑n = (E(G) \ F).indicator 1 := by
  rw [mem_support_iff, coeff_symanzikU] at hn
  by_contra h
  simp only [h, ↓reduceIte] at hn
  exact hn rfl

/-- **The monomials of the first Symanzik polynomial.** A monomial occurs in the first Symanzik
polynomial exactly when its exponent is the indicator of the complement of a spanning forest. -/
theorem mem_support_symanzikU_iff [Nontrivial R] [Finite E(G)] {n : β →₀ ℕ} :
    n ∈ (symanzikU R G).support ↔ ∃ F, G.IsSpanningForest F ∧ ⇑n = (E(G) \ F).indicator 1 := by
  refine ⟨exists_isSpanningForest_of_mem_support_symanzikU, fun h => ?_⟩
  rw [mem_support_iff, coeff_symanzikU]
  simp only [h, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]

/-- The first Symanzik polynomial is homogeneous of degree the size of the complement
of any spanning forest. -/
theorem symanzikU_isHomogeneous_of_isSpanningForest [Finite E(G)] {T : Set β}
    (hT : G.IsSpanningForest T) : (symanzikU R G).IsHomogeneous (E(G) \ T).ncard := by
  rw [symanzikU_eq_sum_prod]
  refine IsHomogeneous.sum _ _ _ fun F hF => ?_
  rw [Finite.mem_toFinset, mem_ofPred_eq] at hF
  exact ncard_sdiff_eq_of_isSpanningForest hF hT ▸ isHomogeneous_prod_X_sdiff F

/-- **Homogeneity.** The first Symanzik polynomial is homogeneous of degree the loop number. -/
theorem symanzikU_isHomogeneous [Finite V(G)] [Finite E(G)] :
    (symanzikU R G).IsHomogeneous (loopNumber G) := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  simpa only [hT.ncard_sdiff_eq_loopNumber] using
    (symanzikU_isHomogeneous_of_isSpanningForest (R := R) hT)

/-- Over a coefficient ring without zero divisors, the zero locus of the first Symanzik
polynomial is invariant under a common nonzero rescaling of the edge weights. -/
@[simp]
theorem eval_symanzikU_smul_eq_zero_iff [NoZeroDivisors R] [Finite E(G)] {t : R}
    {x : β → R} (ht : t ≠ 0) : eval (t • x) (symanzikU R G) = 0 ↔
      eval x (symanzikU R G) = 0 := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  exact not_iff_not.mp ((symanzikU_isHomogeneous_of_isSpanningForest hT).eval_smul_ne_zero_iff ht x)

/-- The first Symanzik polynomial has degree at most one in each variable. -/
theorem degreeOf_symanzikU_le_one [Finite E(G)] (e : β) : degreeOf e (symanzikU R G) ≤ 1 := by
  refine degreeOf_le_iff.mpr fun n hn => ?_
  classical
  obtain ⟨F, -, hn⟩ := exists_isSpanningForest_of_mem_support_symanzikU hn
  rw [hn, indicator_apply]
  split_ifs <;> simp

/-- The first Symanzik polynomial is not zero. -/
theorem symanzikU_ne_zero [Nontrivial R] [Finite E(G)] : symanzikU R G ≠ 0 := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  intro h0
  simpa [h0] using (mem_support_symanzikU_iff (R := R)).mpr ⟨F, hF, Finsupp.ofSupportFinite_coe
    (f := (E(G) \ F).indicator 1) (hf := (E(G) \ F).toFinite.subset support_indicator_subset)⟩

/-- **The first Symanzik polynomial of a forest.** The first Symanzik polynomial is `1` exactly
when the graph is a forest. -/
theorem symanzikU_eq_one_iff [Nontrivial R] [Finite E(G)] : symanzikU R G = 1 ↔ G.IsForest := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- The constant coefficient is `1`, so the edge set itself is a spanning forest.
    have h0 := congrArg (fun p : MvPolynomial β R => p.coeff 0) h
    rw [AddMonoidAlgebra.coeff_one_zero, coeff_symanzikU] at h0
    split_ifs at h0 with h'
    · obtain ⟨F, hF, h0⟩ := h'
      have hE : E(G) \ F = ∅ :=
        indicator_one_inj ℕ (by rw [indicator_empty', ← h0, FunLike.coe_zero])
      rw [← isSpanningForest_edgeSet_iff, ← hF.subset_edgeSet.antisymm (sdiff_eq_empty.mp hE)]
      exact hF
    · exact absurd h0 zero_ne_one
  · -- The edge set is the only spanning forest of a forest.
    have hE := isSpanningForest_edgeSet_iff.mpr h
    have hS : {F | G.IsSpanningForest F} = {E(G)} := by
      ext F
      refine ⟨fun hF => ?_, fun hF => (mem_singleton_iff.mp hF) ▸ hE⟩
      exact (cycleMatroid_isBase_iff.mpr hF).eq_of_subset_isBase (cycleMatroid_isBase_iff.mpr hE)
        hF.subset_edgeSet
    simp [symanzikU_def, hS]

/-- The omitted-edge monomial is nonnegative when all edge coordinates are nonnegative. -/
theorem eval_prod_X_sdiff_nonneg [Preorder R] [ZeroLEOneClass R] [PosMulMono R] [Finite E(G)]
    (F : Set β) {x : β → R} (hx : ∀ e ∈ E(G), 0 ≤ x e) :
    0 ≤ eval x (∏ e ∈ (E(G) \ F).toFinite.toFinset, X e) := by
  rw [map_prod]
  simp only [eval_X]
  exact Finset.prod_nonneg fun e he => hx e ((Finite.mem_toFinset _).mp he).1

/-- The omitted-edge monomial is positive when all edge coordinates are positive. -/
theorem eval_prod_X_sdiff_pos [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R]
    [Nontrivial R] [Finite E(G)] (F : Set β) {x : β → R} (hx : ∀ e ∈ E(G), 0 < x e) :
    0 < eval x (∏ e ∈ (E(G) \ F).toFinite.toFinset, X e) := by
  rw [map_prod]
  simp only [eval_X]
  exact Finset.prod_pos fun e he => hx e ((Finite.mem_toFinset _).mp he).1

/-- **Positivity.** The first Symanzik polynomial is positive at every point whose coordinates on
the edges are positive. -/
theorem eval_symanzikU_pos [PartialOrder R] [IsStrictOrderedRing R] [Finite E(G)] {x : β → R}
    (hx : ∀ e ∈ E(G), 0 < x e) : 0 < eval x (symanzikU R G) := by
  rw [symanzikU_eq_sum_prod, map_sum]
  obtain ⟨F₀, hF₀⟩ := G.exists_isSpanningForest
  exact Finset.sum_pos (fun F _ => eval_prod_X_sdiff_pos F hx) ⟨F₀, by simpa using hF₀⟩

/-- At nonzero values of the edge variables, the first Symanzik polynomial is the product of all
the variables times the sum over spanning forests `F` of the products of the inverse variables of
the edges in `F`. -/
theorem eval_symanzikU_eq_finprod_mul_finsum_inv {K : Type*} [Semifield K] [Finite E(G)]
    {x : β → K} (hx : ∀ e ∈ E(G), x e ≠ 0) :
    eval x (symanzikU K G) =
      (∏ᶠ e ∈ E(G), x e) * ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ e ∈ F, (x e)⁻¹ := by
  rw [symanzikU_eq_sum_prod, map_sum,
    finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFE : F ⊆ E(G) := IsSpanningForest.subset_edgeSet (by simpa using hF)
  rw [map_prod, finprod_mem_mul_finprod_mem_inv hFE (toFinite E(G)) fun e he => hx e (hFE he),
    finprod_mem_eq_finite_toFinset_prod _ (toFinite (E(G) \ F))]
  simp only [eval_X]

/-- **Bridges.** The variable of a bridge does not occur in the first Symanzik polynomial, as a
bridge lies in every spanning forest. -/
theorem notMem_vars_symanzikU_of_isBridge [Finite E(G)] (he : G.IsBridge e) :
    e ∉ vars (symanzikU R G) := by
  rw [mem_vars_iff_mem_support]
  rintro ⟨n, hn, hen⟩
  obtain ⟨F, hF, hn⟩ := exists_isSpanningForest_of_mem_support_symanzikU hn
  rw [Finsupp.mem_support_iff, hn,
    indicator_of_notMem fun h : e ∈ E(G) \ F => h.2 (he.mem_of_isSpanningForest hF)] at hen
  exact hen rfl

/-- The first Symanzik polynomial involves only the variables of the edges of the graph. -/
theorem vars_symanzikU_subset_edgeSet [Finite E(G)] : ↑(vars (symanzikU R G)) ⊆ E(G) := by
  intro e he
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at he
  obtain ⟨n, hn, hen⟩ := he
  obtain ⟨F, -, hn⟩ := exists_isSpanningForest_of_mem_support_symanzikU hn
  rw [Finsupp.mem_support_iff, hn] at hen
  by_contra heE
  exact hen (indicator_of_notMem (fun h : e ∈ E(G) \ F => heE h.1) _)

/-- Evaluation of the first Symanzik polynomial depends only on the edge weights. -/
theorem eval_symanzikU_congr [Finite E(G)] {x x' : β → R}
    (hx : Set.EqOn x x' E(G)) : eval x (symanzikU R G) = eval x' (symanzikU R G) :=
  (symanzikU R G).eval_congr_vars fun _ hi => hx (vars_symanzikU_subset_edgeSet hi)

/-- **Deleting an edge.** Multiplying the first Symanzik polynomial of `G` with an edge `e`
deleted by `X e` gives the sum, over the spanning forests `F` of `G \ e`, of the monomial of the
complement of `F` in all of `E(G)`: the deleted edge `e` lies in every such complement. -/
theorem X_mul_symanzikU_deleteEdges [Finite E(G)] (he : e ∈ E(G)) :
    X e * symanzikU R (G.deleteEdges {e}) =
      ∑ᶠ F ∈ {F | (G.deleteEdges {e}).IsSpanningForest F},
        ∏ᶠ f ∈ E(G) \ F, (X f : MvPolynomial β R) := by
  rw [symanzikU_def, mul_finsum_mem' _ _ finite_setOf_isSpanningForest]
  refine finsum_mem_congr rfl fun F hF => ?_
  have heF : e ∉ F := hF.notMem_of_deleteEdges_singleton
  -- The complement in `E(G)` of `F` is that in `E(G \ e)` together with `e`.
  have hcompl : E(G) \ F = insert e (E(G.deleteEdges {e}) \ F) := by
    ext f
    obtain rfl | hfe := eq_or_ne f e
    · simp [he, heF]
    · simp [hfe]
  rw [hcompl, finprod_mem_insert _ (by simp) (toFinite _)]

/-- **Self-loops.** The variable of a self-loop `e` divides the first Symanzik polynomial, with
quotient the first Symanzik polynomial of the graph with `e` deleted. -/
theorem symanzikU_eq_X_mul_of_isLoopAt [Finite E(G)] {x : α} (h : G.IsLoopAt e x) :
    symanzikU R G = X e * symanzikU R (G.deleteEdges {e}) := by
  have hS : {F | (G.deleteEdges {e}).IsSpanningForest F} = {F | G.IsSpanningForest F} :=
    Set.ext fun _ => h.isSpanningForest_deleteEdges_iff
  rw [X_mul_symanzikU_deleteEdges h.edge_mem, hS, symanzikU_def]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
