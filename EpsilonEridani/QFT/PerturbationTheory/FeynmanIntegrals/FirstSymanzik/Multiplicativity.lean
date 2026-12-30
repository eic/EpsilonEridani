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
theorem symanzikU_union_of_subsingleton_inter_vertexSet [Finite V(G)] [Finite V(H)]
    [Finite E(G)] [Finite E(H)] (hE : Disjoint E(G) E(H))
    (hV : (V(G) ∩ V(H)).Subsingleton) :
    symanzikU R (Compatible.of_disjoint_edgeSet hE).union = symanzikU R G * symanzikU R H := by
  let h := Compatible.of_disjoint_edgeSet hE
  -- Inside `E(G) ∪ E(H)`, the edges outside `E(G)` are those of `H`.
  have hdiff (T : Set β) (hT : T ⊆ E(G) ∪ E(H)) : T \ E(G) = T ∩ E(H) := by
    ext e
    exact ⟨fun he => ⟨he.1, (hT he.1).resolve_left he.2⟩,
      fun he => ⟨he.1, fun heG => disjoint_left.mp hE heG he.2⟩⟩
  have h₁ : E(G) = E(h.union) ∩ E(G) := by rw [h.edgeSet_union, union_inter_cancel_left]
  have h₂ : E(H) = E(h.union) \ E(G) := by
    rw [h.edgeSet_union, union_sdiff_left, hE.symm.sdiff_eq_left]
  -- A forest of the union is a forest of each piece on its edges, and conversely.
  have hP (T : Set β) : h.union.IsSpanningForest T ↔
      T ⊆ E(h.union) ∧ G.IsSpanningForest (T ∩ E(G)) ∧ H.IsSpanningForest (T \ E(G)) := by
    refine ⟨fun hT => ?_, fun ⟨hT, hT₁, hT₂⟩ => ?_⟩
    · have hsub : T ⊆ E(G) ∪ E(H) := h.edgeSet_union ▸ hT.subset_edgeSet
      have := (isSpanningForest_union_iff_of_subsingleton_inter_vertexSet hE hV hsub).mp hT
      exact ⟨hT.subset_edgeSet, this.1, hdiff T hsub ▸ this.2⟩
    · have hsub : T ⊆ E(G) ∪ E(H) := h.edgeSet_union ▸ hT
      exact (isSpanningForest_union_iff_of_subsingleton_inter_vertexSet hE hV hsub).mpr
        ⟨hT₁, hdiff T hsub ▸ hT₂⟩
  rw [symanzikU_def]
  exact (symanzikU_mul_symanzikU_eq_finsum h₁ h₂ hP).symm

/-- Disjoint unions multiply first Symanzik polynomials. -/
theorem symanzikU_union_of_disjoint [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H)) (hV : Disjoint V(G) V(H)) :
    symanzikU R (Compatible.of_disjoint_edgeSet hE).union = symanzikU R G * symanzikU R H :=
  symanzikU_union_of_subsingleton_inter_vertexSet hE
    (by simp [Set.disjoint_iff_inter_eq_empty.mp hV])

/-- Gluing two finite multigraphs at one vertex multiplies their first Symanzik polynomials. -/
theorem symanzikU_union_of_inter_vertexSet_eq_singleton
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)] (hE : Disjoint E(G) E(H))
    {x : α} (hV : V(G) ∩ V(H) = {x}) :
    symanzikU R (Compatible.of_disjoint_edgeSet hE).union = symanzikU R G * symanzikU R H :=
  symanzikU_union_of_subsingleton_inter_vertexSet hE (by simp [hV])

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
