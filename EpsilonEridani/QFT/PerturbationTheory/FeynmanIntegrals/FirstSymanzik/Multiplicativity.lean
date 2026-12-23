/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic

/-!
# Multiplicativity of the first Symanzik polynomial

When finite multigraphs have disjoint edges and at most one common vertex, their spanning forests
are exactly unions of a spanning forest of each piece. Consequently the first Symanzik polynomial
of the union is the product of those of the pieces. This covers disconnected graphs and the gluing
of two graphs at a single vertex, as needed for decomposing graphs into blocks.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §3.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
-/

public section

open Set Graph MvPolynomial
open scoped Finset

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommSemiring R] {G H : Graph α β}

/-- The first Symanzik polynomial is multiplicative over an edge-disjoint union of finite
multigraphs whose vertex sets have at most one common element. -/
theorem symanzikU_union_of_subsingleton_inter [Finite V(G)] [Finite V(H)]
    [Finite E(G)] [Finite E(H)] (hE : Disjoint E(G) E(H))
    (hV : (V(G) ∩ V(H)).Subsingleton) :
    symanzikU R (Compatible.of_disjoint_edgeSet hE).union = symanzikU R G * symanzikU R H := by
  classical
  let h := Compatible.of_disjoint_edgeSet hE
  -- A forest of the union determines its two pieces by intersection with their edge sets.
  have hparts (F T : Set β) (hFG : F ⊆ E(G)) (hTH : T ⊆ E(H)) :
      (F ∪ T) ∩ E(G) = F ∧ (F ∪ T) ∩ E(H) = T := by
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hFG,
        disjoint_iff_inter_eq_empty.mp (hE.symm.mono_left hTH), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hTH,
        disjoint_iff_inter_eq_empty.mp (hE.mono_left hFG), empty_union]
  rw [symanzikU_def R h.union, finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest,
    symanzikU_def R G, finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest,
    symanzikU_def R H, finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun F => (F ∩ E(G), F ∩ E(H))) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_product] at hF ⊢
    exact (isSpanningForest_union_iff_of_subsingleton_inter hE hV
      (by simpa using hF.subset_edgeSet)).mp hF
  · intro p hp
    simp only [Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hp ⊢
    have hp' := hparts p.1 p.2 hp.1.subset_edgeSet hp.2.subset_edgeSet
    apply (isSpanningForest_union_iff_of_subsingleton_inter hE hV
      (union_subset (hp.1.subset_edgeSet.trans subset_union_left)
        (hp.2.subset_edgeSet.trans subset_union_right))).mpr
    rw [hp'.1, hp'.2]
    exact hp
  · intro F hF
    simp only [Finite.mem_toFinset, mem_ofPred_eq] at hF
    rw [← inter_union_distrib_left, inter_eq_left.mpr (by simpa using hF.subset_edgeSet)]
  · intro p hp
    simp only [Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hp
    have hp' := hparts p.1 p.2 hp.1.subset_edgeSet hp.2.subset_edgeSet
    exact Prod.ext hp'.1 hp'.2
  · intro F _
    -- The complementary edge monomial factors into products on disjoint edge sets.
    rw [h.edgeSet_union, union_sdiff_distrib,
      finprod_mem_union (hE.mono sdiff_subset sdiff_subset) (toFinite _) (toFinite _)]
    simp only [sdiff_inter_self_eq_sdiff]

/-- Disjoint unions multiply first Symanzik polynomials. -/
theorem symanzikU_union_of_disjoint [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H)) (hV : Disjoint V(G) V(H)) :
    symanzikU R (Compatible.of_disjoint_edgeSet hE).union = symanzikU R G * symanzikU R H :=
  symanzikU_union_of_subsingleton_inter hE (by simp [Set.disjoint_iff_inter_eq_empty.mp hV])

/-- Gluing two finite multigraphs at one vertex multiplies their first Symanzik polynomials. -/
theorem symanzikU_union_of_inter_vertexSet_eq_singleton
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)] (hE : Disjoint E(G) E(H))
    {x : α} (hV : V(G) ∩ V(H) = {x}) :
    symanzikU R (Compatible.of_disjoint_edgeSet hE).union = symanzikU R G * symanzikU R H :=
  symanzikU_union_of_subsingleton_inter hE (by simp [hV])

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
