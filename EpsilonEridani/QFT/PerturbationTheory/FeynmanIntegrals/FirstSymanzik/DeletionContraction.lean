/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
import EpsilonEridani.Mathematics.Graph.Bridge

/-!
# Deletion and contraction for the first Symanzik polynomial

The first Symanzik polynomial `U_G` obeys the deletion–contraction recursion of a graph
polynomial. For an edge `e` of `G` that is neither a bridge nor a self-loop,
`U_G = X e * U_{G \ e} + U_{G / e}`,
where `G \ e` is `G` with `e` deleted and `G / e` is `G` with `e` contracted. The spanning forests
of `G` not containing `e` are those of `G \ e`, and each contributes the extra factor `X e`; those
containing `e` correspond, by removing `e`, to the spanning forests of `G / e`. A bridge lies in
every spanning forest, so for a bridge only the second term survives and `U_G = U_{G / e}`. The
remaining case, a self-loop, is `symanzikU_eq_X_mul_of_isLoopAt`: `U_G = X e * U_{G \ e}`.

Together with the value `1` on graphs without edges, these three cases determine `U_G` by
induction on the number of edges.

## Main results

* `symanzikU_eq_X_mul_deleteEdges_add_contract`: `U_G = X e * U_{G \ e} + U_{G / e}` for an edge
  that is neither a bridge nor a self-loop.
* `symanzikU_eq_contract_of_isBridge`: `U_G = U_{G / e}` for a bridge `e`.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §5.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
-/

public section

open Set Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommSemiring R] {G : Graph α β} {e : β} {x : α}

/-- **Spanning forests through a non-self-loop.** The part of the first Symanzik polynomial
coming from the spanning forests that contain an edge `e` which is not a self-loop is the first
Symanzik polynomial of `G` with `e` contracted: removing `e` matches these forests with the
spanning forests of `G / e`, and leaves their complementary monomials unchanged. -/
private theorem finsum_isSpanningForest_mem_eq_symanzikU_contract (h : G.IsNonloopAt e x) :
    ∑ᶠ F ∈ {F | G.IsSpanningForest F ∧ e ∈ F}, ∏ᶠ f ∈ E(G) \ F, (X f : MvPolynomial β R) =
      symanzikU R (G.contract {e}) := by
  have himage : {F | G.IsSpanningForest F ∧ e ∈ F} =
      insert e '' {F | (G.contract {e}).IsSpanningForest F} := by
    ext F
    simp only [mem_ofPred_eq, mem_image, h.isSpanningForest_contract_singleton_iff]
    constructor
    · rintro ⟨hF, heF⟩
      have hins : insert e (F \ {e}) = F := by rw [insert_sdiff_singleton, insert_eq_of_mem heF]
      exact ⟨F \ {e}, ⟨by rwa [hins], fun h => h.2 rfl⟩, hins⟩
    · rintro ⟨F', ⟨hF', -⟩, rfl⟩
      exact ⟨hF', mem_insert e F'⟩
  rw [himage, finsum_mem_image ((insert_injOn_notMem e).mono fun F hF =>
    (h.isSpanningForest_contract_singleton_iff.mp hF).2), symanzikU_def]
  refine finsum_mem_congr rfl fun F _ => ?_
  rw [edgeSet_contract, sdiff_sdiff, singleton_union]

/-- **Deletion–contraction.** For an edge `e` of `G` that is neither a bridge nor a self-loop, the
first Symanzik polynomial is `U_G = X e * U_{G \ e} + U_{G / e}`. -/
theorem symanzikU_eq_X_mul_deleteEdges_add_contract [Finite E(G)] (h : G.IsNonloopAt e x)
    (hb : ¬ G.IsBridge e) :
    symanzikU R G =
      X e * symanzikU R (G.deleteEdges {e}) + symanzikU R (G.contract {e}) := by
  -- Split the spanning forests of `G` according to whether they contain `e`.
  have hS : {F | G.IsSpanningForest F} =
      {F | (G.deleteEdges {e}).IsSpanningForest F} ∪ {F | G.IsSpanningForest F ∧ e ∈ F} := by
    ext F
    simp only [mem_union, mem_ofPred_eq, isSpanningForest_deleteEdges_singleton_iff hb]
    tauto
  have hdisj : Disjoint {F | (G.deleteEdges {e}).IsSpanningForest F}
      {F | G.IsSpanningForest F ∧ e ∈ F} :=
    disjoint_left.mpr fun F hF hF' =>
      ((isSpanningForest_deleteEdges_singleton_iff hb).mp hF).2 hF'.2
  rw [symanzikU_def R G, hS, finsum_mem_union hdisj finite_setOf_isSpanningForest
    (finite_setOf_isSpanningForest.subset fun F hF => hF.1),
    finsum_isSpanningForest_mem_eq_symanzikU_contract h, X_mul_symanzikU_deleteEdges h.edge_mem]

/-- **Contraction of a bridge.** Contracting a bridge does not change the first Symanzik
polynomial: every spanning forest contains the bridge. -/
theorem symanzikU_eq_contract_of_isBridge (hb : G.IsBridge e) :
    symanzikU R G = symanzikU R (G.contract {e}) := by
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet hb.mem_edgeSet
  have hS : {F | G.IsSpanningForest F} = {F | G.IsSpanningForest F ∧ e ∈ F} :=
    ext fun F => (and_iff_left_of_imp hb.mem_of_isSpanningForest).symm
  rw [symanzikU_def R G, hS,
    finsum_isSpanningForest_mem_eq_symanzikU_contract (hb.isNonloopAt hxy.inc_left)]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
