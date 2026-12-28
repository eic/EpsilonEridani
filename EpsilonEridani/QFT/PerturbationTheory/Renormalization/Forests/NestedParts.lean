/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Basic
public import EpsilonEridani.Mathematics.Graph.Contract.Subgraph

/-!
# Nested families of renormalisation parts and the iterated coproduct

The subgraph coproduct of Connes and Kreimer sums over sets of pairwise disjoint proper
renormalisation parts `M` of a graph `G`, with the product of the members of `M` in the left factor
and the graph `G / M`, in which each member is contracted to a vertex, in the right factor. It is
coassociative because the two ways of choosing a nested pair of such sets agree:

* choose `M` in `G`, and then a set `K` of parts of `G / M`;
* choose `N` in `G`, and then a set of parts of each member of `N`, possibly the member itself.

This file constructs that bijection (`nestedPartsEquiv`) and the isomorphisms between the
corresponding graphs. It rests on the description of the renormalisation parts of `G / M` as the
images of those renormalisation parts of `G` outside `M` that contain or avoid each member of `M`.

Contraction uses the union of the edge sets of the members, as in
`EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Isomorphism`. The degree of
divergence of `G / M` depends on the label of the vertex that replaces a part, so it is a separate
function, related to the degree on `G` by the hypothesis `IsContractedDegree`.

## Main definitions

* `IsContractedDegree ω G M ω'`: contracting `M` does not change the divergence test.
* `contractPartsEquiv`: the sets of disjoint parts of `G / M` are the sets of disjoint parts of `G`
  that lie above `M`.
* `refinementEquiv`: the sets of disjoint parts below `N` are families of sets of disjoint parts of
  the members of `N`.
* `nestedPartsEquiv`: the bijection of the index sets of the iterated coproduct.
* `nestedPartsCographIso`, `nestedPartsPartIso`: the isomorphisms `(G / M) / (N / M) ≅ G / N` and
  `δ / M ≅` image of `δ` in `G / M`.

## Main statements

* `IsZimmermannForest.isRenormalizationPart_contractSubgraph_iff`: the renormalisation parts of a
  contraction.

## References

* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2.
-/

public section

open Set Graph
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {α β : Type*} {ω : Graph α β → ℝ} {G H γ δ : Graph α β} {M N : Set (Graph α β)}

/-! ### Renormalisation parts of a contraction -/

/-- For a family `M` of renormalisation parts of `G`, a subgraph `H` contains with a vertex every
line of the family at that vertex exactly when each member of `M` is contained in `H` or disjoint
from `H`. -/
theorem IsZimmermannForest.isClosedSubgraph_restrict_iff (hM : IsZimmermannForest ω G M)
    (hH : H ≤ G) :
    H.restrict (⋃ γ ∈ M, E(γ)) ≤c G.restrict (⋃ γ ∈ M, E(γ)) ↔ ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H :=
  isClosedSubgraph_restrict_biUnion_edgeSet_iff hM.subset_Iic
    (fun _ hγ => (hM.isRenormalizationPart hγ).isOneParticleIrreducible.connected) hH

/-- A connected subgraph with a line, all of whose lines belong to a family of pairwise disjoint
renormalisation parts, each contained in it or disjoint from it, is a member of the family. -/
theorem IsZimmermannForest.mem_of_edgeSet_subset (hM : IsZimmermannForest ω G M)
    (hdisj : M.PairwiseDisjoint id) (hH : H ≤ G) (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H)
    (hc : H.Connected) (hne : E(H).Nonempty) (hsub : E(H) ⊆ ⋃ γ ∈ M, E(γ)) : H ∈ M := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨γ, hγ, heγ⟩ := mem_iUnion₂.mp (hsub he)
  obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
  have hx : x ∈ V(γ) := ((IsSubgraph.isLink_iff (hM.le hγ) heγ).mpr (hl.mono hH)).left_mem
  have hle : γ ≤ H := (hMH γ hγ).resolve_right (not_disjoint_of_mem_mem hx hl.left_mem)
  -- Every line of `H` at a vertex of `γ` belongs to `γ`, since the parts are disjoint.
  have hcl : γ ≤c H := .mk' hle fun f z ⟨w, hf⟩ hz => by
    obtain ⟨γ', hγ', hfγ'⟩ := mem_iUnion₂.mp (hsub hf.edge_mem)
    have hz' : z ∈ V(γ') :=
      ((IsSubgraph.isLink_iff (hM.le hγ') hfγ').mpr (hf.mono hH)).left_mem
    exact hdisj.elim hγ hγ' (not_disjoint_of_mem_mem hz hz') ▸ hfγ'
  exact hc.ext_of_isClosedSubgraph hcl ⟨x, hx⟩ ▸ hγ

/-- The image of a subgraph `H` under contraction of a family `M` of renormalisation parts, each
contained in `H` or disjoint from it, is one-particle irreducible exactly when `H` is. -/
theorem IsZimmermannForest.isOneParticleIrreducible_contractSubgraph_iff
    (hM : IsZimmermannForest ω G M) (hH : H ≤ G) (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) :
    (G.contractSubgraph (⋃ γ ∈ M, E(γ)) H).IsOneParticleIrreducible ↔
      H.IsOneParticleIrreducible := by
  rw [GraphIso.isOneParticleIrreducible_iff
    (contractSubgraphIso ((hM.isClosedSubgraph_restrict_iff hH).mpr hMH)),
    isOneParticleIrreducible_contract_iff, isOneParticleIrreducible_iff]
  refine and_congr_right fun _ => ⟨fun h e he => ?_, fun h e _ => h e⟩
  -- A bridge of `H` on a line of a part `γ` would be a bridge of `γ`.
  by_cases heM : e ∈ ⋃ γ ∈ M, E(γ)
  · obtain ⟨γ, hγ, heγ⟩ := mem_iUnion₂.mp heM
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet heγ
    have hl' := (IsSubgraph.isLink_iff hH he.mem_edgeSet).mpr (hl.mono (hM.le hγ))
    have hle := (hMH γ hγ).resolve_right (not_disjoint_of_mem_mem hl.left_mem hl'.left_mem)
    exact (hM.isRenormalizationPart hγ).isOneParticleIrreducible.not_isBridge e
      (he.anti_of_mem hle heγ)
  · exact h e heM he

variable {ω' : Graph (Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) β → ℝ}

/-- The degree `ω'` on subgraphs of the contraction of `G` by the family `M` is a *contracted
degree* of `ω` if contraction does not change the sign test for divergence. Precisely, let `H` be a
one-particle-irreducible subgraph of `G` that is not in `M` and contains or is disjoint from each
member of `M`; then the image of `H` has non-negative degree exactly when `H` does.

In a strictly renormalisable theory the degree of a connected graph depends only on its external
legs, which contraction preserves. The degree `ω'` is a separate argument because the vertex that
replaces a part carries the external structure of that part. -/
def IsContractedDegree (ω : Graph α β → ℝ) (G : Graph α β) (M : Set (Graph α β))
    (ω' : Graph (Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) β → ℝ) : Prop :=
  ∀ H ≤ G, (∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) → H.IsOneParticleIrreducible → H ∉ M →
    (0 ≤ ω' (G.contractSubgraph (⋃ γ ∈ M, E(γ)) H) ↔ 0 ≤ ω H)

theorem isContractedDegree_iff : IsContractedDegree ω G M ω' ↔
    ∀ H ≤ G, (∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) → H.IsOneParticleIrreducible → H ∉ M →
      (0 ≤ ω' (G.contractSubgraph (⋃ γ ∈ M, E(γ)) H) ↔ 0 ≤ ω H) := Iff.rfl

/-- Assigning to a subgraph of the contraction the degree of its preimage in `G` gives a contracted
degree. -/
theorem IsZimmermannForest.isContractedDegree_contractPreimage (hM : IsZimmermannForest ω G M) :
    IsContractedDegree ω G M fun κ => ω (G.contractPreimage (⋃ γ ∈ M, E(γ)) κ) :=
  fun H hH hMH _ _ => by
    simp only [contractPreimage_contractSubgraph hH ((hM.isClosedSubgraph_restrict_iff hH).mpr hMH)]

/-- Contract a family `M` of pairwise disjoint renormalisation parts of `G`, and let each member of
`M` be contained in `H` or disjoint from `H`. The image of `H` is a renormalisation part of the
contraction exactly when `H` is a renormalisation part of `G` that is not a member of `M`: the
members of `M` themselves become bare vertices. -/
theorem IsZimmermannForest.isRenormalizationPart_contractSubgraph_iff
    (hM : IsZimmermannForest ω G M) (hdisj : M.PairwiseDisjoint id) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) (hω : IsContractedDegree ω G M ω') :
    IsRenormalizationPart ω' (G.contract (⋃ γ ∈ M, E(γ)))
        (G.contractSubgraph (⋃ γ ∈ M, E(γ)) H) ↔ IsRenormalizationPart ω G H ∧ H ∉ M := by
  simp only [isRenormalizationPart_iff, contractSubgraph_le hH, hH, true_and,
    hM.isOneParticleIrreducible_contractSubgraph_iff hH hMH, edgeSet_contractSubgraph]
  constructor
  · rintro ⟨hirr, ⟨e, he, heM⟩, hdeg⟩
    have hnot : H ∉ M := fun h => heM (mem_biUnion h he)
    exact ⟨⟨hirr, ⟨e, he⟩, (hω H hH hMH hirr hnot).mp hdeg⟩, hnot⟩
  · rintro ⟨⟨hirr, hne, hdeg⟩, hnot⟩
    refine ⟨hirr, sdiff_nonempty.mpr fun hsub => hnot ?_, (hω H hH hMH hirr hnot).mpr hdeg⟩
    exact hM.mem_of_edgeSet_subset hdisj hH hMH hirr.connected hne hsub

/-! ### Families above a given family -/

/-- If every member of `M` lies in a member of a pairwise disjoint family `N`, then each member of
`M` is contained in a given member of `N` or disjoint from it. -/
theorem le_or_disjoint_of_forall_exists_le (hN : N.PairwiseDisjoint id)
    (hMN : ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ) (hδ : δ ∈ N) (hγ : γ ∈ M) : γ ≤ δ ∨ Disjoint γ δ := by
  obtain ⟨δ', hδ', hle⟩ := hMN γ hγ
  rcases eq_or_ne δ' δ with rfl | hne
  · exact .inl hle
  · exact .inr ((hN hδ' hδ hne).mono_left hle)

/-- Contracting the members of `M` and then the images of the members of `N` outside `M` contracts
the members of `N`, when every member of `M` lies in a member of `N`. -/
theorem biUnion_edgeSet_union_contractSubgraph (G : Graph α β) (hMN : ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ) :
    (⋃ γ ∈ M, E(γ)) ∪ ⋃ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M), E(κ) =
      ⋃ δ ∈ N, E(δ) := by
  rw [biUnion_image]
  simp only [edgeSet_contractSubgraph]
  ext e
  simp only [mem_union, mem_iUnion, mem_sdiff, exists_prop]
  constructor
  · rintro (⟨γ, hγ, he⟩ | ⟨δ, hδ, he, -⟩)
    · obtain ⟨δ, hδ, hle⟩ := hMN γ hγ
      exact ⟨δ, hδ, hle.edgeSet_mono he⟩
    · exact ⟨δ, hδ.1, he⟩
  · rintro ⟨δ, hδ, he⟩
    by_cases h : ∃ γ ∈ M, e ∈ E(γ)
    · exact .inl h
    · exact .inr ⟨δ, ⟨hδ, fun hM => h ⟨δ, hM, he⟩⟩, he, h⟩

/-- The preimage of a subgraph of the contraction contains each member of `M` or is disjoint from
it. -/
theorem IsZimmermannForest.le_contractPreimage_or_disjoint (hM : IsZimmermannForest ω G M)
    {κ : Graph (Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) β}
    (hκ : κ ≤ G.contract (⋃ γ ∈ M, E(γ))) (hγ : γ ∈ M) :
    γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ ∨
      Disjoint γ (G.contractPreimage (⋃ γ ∈ M, E(γ)) κ) :=
  (hM.isClosedSubgraph_restrict_iff (G.contractPreimage_le _ κ)).mp
    (isClosedSubgraph_restrict_contractPreimage hκ) γ hγ

/-- The renormalisation parts of the contraction are the images of those subgraphs of `G` which are
renormalisation parts outside `M`. -/
theorem IsZimmermannForest.isRenormalizationPart_contract_iff
    (hM : IsZimmermannForest ω G M) (hdisj : M.PairwiseDisjoint id)
    (hω : IsContractedDegree ω G M ω')
    {κ : Graph (Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) β}
    (hκ : κ ≤ G.contract (⋃ γ ∈ M, E(γ))) :
    IsRenormalizationPart ω' (G.contract (⋃ γ ∈ M, E(γ))) κ ↔
      IsRenormalizationPart ω G (G.contractPreimage (⋃ γ ∈ M, E(γ)) κ) ∧
        G.contractPreimage (⋃ γ ∈ M, E(γ)) κ ∉ M := by
  have hle := G.contractPreimage_le (⋃ γ ∈ M, E(γ)) κ
  have hMκ := fun γ hγ => hM.le_contractPreimage_or_disjoint (γ := γ) hκ hγ
  have h := hM.isRenormalizationPart_contractSubgraph_iff hdisj hle hMκ hω
  rwa [contractSubgraph_contractPreimage hκ] at h

/-- The images of the members of `N` outside `M` form an index of the coproduct of the
contraction. -/
theorem IsNormalForest.image_contractSubgraph_sdiff (hM : IsZimmermannForest ω G M)
    (hMdisj : M.PairwiseDisjoint id)
    (hω : IsContractedDegree ω G M ω')
    (hN : IsNormalForest ω G N) (hdisj : N.PairwiseDisjoint id)
    (hMN : ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ) :
    IsNormalForest ω' (G.contract (⋃ γ ∈ M, E(γ)))
        (G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M)) ∧
      (G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M)).PairwiseDisjoint id := by
  have hle {δ} (hδ : δ ∈ N) : δ ≤ G := hN.isZimmermannForest.le hδ
  have hMδ {δ} (hδ : δ ∈ N) : ∀ γ ∈ M, γ ≤ δ ∨ Disjoint γ δ := fun γ hγ =>
    le_or_disjoint_of_forall_exists_le hdisj hMN hδ hγ
  have hcl {δ} (hδ : δ ∈ N) := (hM.isClosedSubgraph_restrict_iff (hle hδ)).mpr (hMδ hδ)
  rw [isNormalForest_and_pairwiseDisjoint_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    refine ⟨(hM.isRenormalizationPart_contractSubgraph_iff hMdisj (hle hδ.1) (hMδ hδ.1) hω).mpr
        ⟨hN.isZimmermannForest.isRenormalizationPart hδ.1, hδ.2⟩,
      (contractSubgraph_le (hle hδ.1)).lt_of_ne fun h => (hN.lt hδ.1).ne ?_⟩
    rw [← contractPreimage_contractSubgraph (hle hδ.1) (hcl hδ.1), h, ← contractSubgraph_self,
      contractPreimage_contractSubgraph le_rfl .rfl]
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨δ', hδ', rfl⟩ hne
    exact (disjoint_contractSubgraph_iff (hcl hδ.1)).mpr
      (hdisj hδ.1 hδ'.1 fun h => hne (congrArg _ h))

/-- The preimages of an index `K` of the coproduct of the contraction, together with the members of
`M` that lie in none of them, form an index of the coproduct of `G`. -/
theorem IsNormalForest.image_contractPreimage_union (hM : IsNormalForest ω G M)
    (hMdisj : M.PairwiseDisjoint id)
    (hω : IsContractedDegree ω G M ω')
    {K : Set (Graph (Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) β)}
    (hK : IsNormalForest ω' (G.contract (⋃ γ ∈ M, E(γ))) K) (hdisj : K.PairwiseDisjoint id) :
    IsNormalForest ω G (G.contractPreimage (⋃ γ ∈ M, E(γ)) '' K ∪
        {γ ∈ M | ∀ κ ∈ K, ¬ γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ}) ∧
      (G.contractPreimage (⋃ γ ∈ M, E(γ)) '' K ∪
        {γ ∈ M | ∀ κ ∈ K, ¬ γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ}).PairwiseDisjoint id := by
  have hle {κ} (hκ : κ ∈ K) := hK.isZimmermannForest.le hκ
  have hMf := hM.isZimmermannForest
  rw [isNormalForest_and_pairwiseDisjoint_iff]
  constructor
  · rintro _ (⟨κ, hκ, rfl⟩ | ⟨hγ, -⟩)
    · refine ⟨((hMf.isRenormalizationPart_contract_iff hMdisj hω (hle hκ)).mp
        (hK.isZimmermannForest.isRenormalizationPart hκ)).1,
        (G.contractPreimage_le _ κ).lt_of_ne fun h => (hK.lt hκ).ne ?_⟩
      rw [← contractSubgraph_contractPreimage (hle hκ), h, contractSubgraph_self]
    · exact ⟨hMf.isRenormalizationPart hγ, hM.lt hγ⟩
  · refine pairwiseDisjoint_union.mpr ⟨?_, hMdisj.subset fun _ h => h.1, ?_⟩
    · rintro _ ⟨κ, hκ, rfl⟩ _ ⟨κ', hκ', rfl⟩ hne
      rw [Function.onFun, id, id, ← disjoint_contractSubgraph_iff
        (isClosedSubgraph_restrict_contractPreimage (hle hκ)),
        contractSubgraph_contractPreimage (hle hκ), contractSubgraph_contractPreimage (hle hκ')]
      exact hdisj hκ hκ' fun h => hne (congrArg _ h)
    · rintro _ ⟨κ, hκ, rfl⟩ γ ⟨hγ, hnot⟩ -
      exact ((hMf.le_contractPreimage_or_disjoint (hle hκ) hγ).resolve_left (hnot κ hκ)).symm

/-- **Families of parts of a contraction.** Let `M` be a set of pairwise disjoint proper
renormalisation parts of `G`. The sets of pairwise disjoint proper renormalisation parts of the
contraction of `G` by `M` correspond to those sets `N` of pairwise disjoint proper renormalisation
parts of `G` for which every member of `M` lies in a member of `N`: contract the members of `N`
that are not themselves in `M`. -/
def contractPartsEquiv (hM : IsNormalForest ω G M) (hdisj : M.PairwiseDisjoint id)
    (hω : IsContractedDegree ω G M ω') :
    {N // (IsNormalForest ω G N ∧ N.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ} ≃
      {K // IsNormalForest ω' (G.contract (⋃ γ ∈ M, E(γ))) K ∧ K.PairwiseDisjoint id} where
  toFun N := ⟨G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N.val \ M),
    N.property.1.1.image_contractSubgraph_sdiff hM.isZimmermannForest hdisj hω
      N.property.1.2 N.property.2⟩
  invFun K := ⟨G.contractPreimage (⋃ γ ∈ M, E(γ)) '' K.val ∪
      {γ ∈ M | ∀ κ ∈ K.val, ¬ γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ},
    hM.image_contractPreimage_union hdisj hω K.property.1 K.property.2, fun γ hγ => by
      by_cases h : ∀ κ ∈ K.val, ¬ γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ
      · exact ⟨γ, .inr ⟨hγ, h⟩, le_rfl⟩
      · push Not at h
        obtain ⟨κ, hκ, hle⟩ := h
        exact ⟨_, .inl ⟨κ, hκ, rfl⟩, hle⟩⟩
  left_inv := by
    rintro ⟨N, ⟨hN, hNd⟩, hMN⟩
    have hpre {δ} (hδ : δ ∈ N) : G.contractPreimage (⋃ γ ∈ M, E(γ))
        (G.contractSubgraph (⋃ γ ∈ M, E(γ)) δ) = δ :=
      contractPreimage_contractSubgraph (hN.isZimmermannForest.le hδ)
        ((hM.isZimmermannForest.isClosedSubgraph_restrict_iff (hN.isZimmermannForest.le hδ)).mpr
          fun γ hγ => le_or_disjoint_of_forall_exists_le hNd hMN hδ hγ)
    apply Subtype.ext
    ext δ
    constructor
    · rintro (⟨_, ⟨δ, hδ, rfl⟩, rfl⟩ | ⟨hδ, hnot⟩)
      · exact (hpre hδ.1).symm ▸ hδ.1
      · -- A member `δ` of `M` in no member of `N` outside `M` equals the member of `N` above it.
        obtain ⟨δ', hδ', hle⟩ := hMN δ hδ
        by_cases hM' : δ' ∈ M
        · exact hdisj.eq_of_le hδ hM'
            (hM.isZimmermannForest.isRenormalizationPart hδ).ne_bot hle ▸ hδ'
        · exact (hnot _ ⟨δ', ⟨hδ', hM'⟩, rfl⟩ ((hpre hδ').symm ▸ hle)).elim
    · intro hδ
      by_cases hδM : δ ∈ M
      · refine .inr ⟨hδM, ?_⟩
        rintro _ ⟨δ', hδ', rfl⟩ hle
        rw [hpre hδ'.1] at hle
        exact hδ'.2 (hNd.eq_of_le hδ hδ'.1
          (hN.isZimmermannForest.isRenormalizationPart hδ).ne_bot hle ▸ hδM)
      · exact .inl ⟨_, ⟨δ, ⟨hδ, hδM⟩, rfl⟩, hpre hδ⟩
  right_inv := by
    rintro ⟨K, hK, hKd⟩
    have hpart {κ} (hκ : κ ∈ K) := (hM.isZimmermannForest.isRenormalizationPart_contract_iff
      hdisj hω (hK.isZimmermannForest.le hκ)).mp (hK.isZimmermannForest.isRenormalizationPart hκ)
    apply Subtype.ext
    ext κ
    constructor
    · rintro ⟨_, ⟨⟨κ, hκ, rfl⟩ | ⟨hγ, -⟩, hnot⟩, rfl⟩
      · rwa [contractSubgraph_contractPreimage (hK.isZimmermannForest.le hκ)]
      · exact (hnot hγ).elim
    · exact fun hκ => ⟨_, ⟨.inl ⟨κ, hκ, rfl⟩, (hpart hκ).2⟩,
        contractSubgraph_contractPreimage (hK.isZimmermannForest.le hκ)⟩

@[simp]
theorem coe_contractPartsEquiv_apply (hM : IsNormalForest ω G M) (hdisj : M.PairwiseDisjoint id)
    (hω : IsContractedDegree ω G M ω')
    (N : {N // (IsNormalForest ω G N ∧ N.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ}) :
    (contractPartsEquiv hM hdisj hω N).val =
      G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N.val \ M) := (rfl)

/-- The inverse correspondence takes the preimages of the parts of the contraction and the members
of `M` that lie in none of them. -/
@[simp]
theorem coe_contractPartsEquiv_symm_apply (hM : IsNormalForest ω G M)
    (hdisj : M.PairwiseDisjoint id) (hω : IsContractedDegree ω G M ω')
    (K : {K // IsNormalForest ω' (G.contract (⋃ γ ∈ M, E(γ))) K ∧ K.PairwiseDisjoint id}) :
    ((contractPartsEquiv hM hdisj hω).symm K).val =
      G.contractPreimage (⋃ γ ∈ M, E(γ)) '' K.val ∪
        {γ ∈ M | ∀ κ ∈ K.val, ¬ γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ} := (rfl)

/-- **Refinements of a family of parts.** Let `N` be a set of pairwise disjoint renormalisation
parts of `G`. A set of pairwise disjoint renormalisation parts of `G`, each of which lies in a
member of `N`, is the same as a choice, for each member of `N`, of a set of pairwise disjoint
renormalisation parts of it. The chosen set may consist of the member of `N` itself. -/
def refinementEquiv (hN : IsZimmermannForest ω G N) (hdisj : N.PairwiseDisjoint id) :
    {M // (IsZimmermannForest ω G M ∧ M.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ} ≃
      ((δ : N) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) where
  toFun M δ := ⟨{γ ∈ M.val | γ ≤ δ}, (isZimmermannForest_iff_of_le (hN.le δ.property)).mpr
    ⟨M.property.1.1.mono fun _ h => h.1, fun _ h => h.2⟩, M.property.1.2.subset fun _ h => h.1⟩
  invFun Φ := ⟨⋃ δ, (Φ δ).val, by
    have hle (δ : N) {γ} (hγ : γ ∈ (Φ δ).val) : γ ≤ δ := (Φ δ).property.1.le hγ
    have hd : (⋃ δ, (Φ δ).val).PairwiseDisjoint id := by
      intro γ hγ γ' hγ' hne
      obtain ⟨δ, hγ⟩ := mem_iUnion.mp hγ
      obtain ⟨δ', hγ'⟩ := mem_iUnion.mp hγ'
      rcases eq_or_ne δ δ' with rfl | h
      · exact (Φ δ).property.2 hγ hγ' hne
      · exact (hdisj δ.property δ'.property (Subtype.coe_ne_coe.mpr h)).mono (hle δ hγ) (hle δ' hγ')
    refine ⟨⟨isZimmermannForest_of_pairwiseDisjoint (fun γ hγ => ?_) hd, hd⟩, fun γ hγ => ?_⟩
    · obtain ⟨δ, hγ⟩ := mem_iUnion.mp hγ
      exact ((Φ δ).property.1.isRenormalizationPart hγ).mono (hN.le δ.property)
    · obtain ⟨δ, hγ⟩ := mem_iUnion.mp hγ
      exact ⟨δ, δ.property, hle δ hγ⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext γ
    simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun ⟨_, _, hγ, _⟩ => hγ, fun hγ =>
      (M.property.2 γ hγ).imp fun _ h => ⟨h.1, hγ, h.2⟩⟩
  right_inv Φ := by
    funext δ
    apply Subtype.ext
    ext γ
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨⟨δ', hγ⟩, hle⟩ => ?_, fun hγ => ⟨⟨δ, hγ⟩, (Φ δ).property.1.le hγ⟩⟩
    -- A renormalisation part lies in at most one member of `N`.
    have hpart := (Φ δ').property.1.isRenormalizationPart hγ
    obtain rfl : δ' = δ := Subtype.ext
      (hdisj.elim' δ'.property δ.property fun h =>
        hpart.ne_bot (le_bot_iff.mp (h ▸ le_inf hpart.le hle)))
    exact hγ

@[simp]
theorem coe_refinementEquiv_apply (hN : IsZimmermannForest ω G N) (hdisj : N.PairwiseDisjoint id)
    (M : {M // (IsZimmermannForest ω G M ∧ M.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ})
    (δ : N) : (refinementEquiv hN hdisj M δ).val = {γ ∈ M.val | γ ≤ δ} := (rfl)

@[simp]
theorem coe_refinementEquiv_symm_apply (hN : IsZimmermannForest ω G N)
    (hdisj : N.PairwiseDisjoint id)
    (Φ : (δ : N) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) :
    ((refinementEquiv hN hdisj).symm Φ).val = ⋃ δ, (Φ δ).val := (rfl)

/-! ### The two iterations of the coproduct -/

/-- **The nested families of the iterated coproduct.** Applying the subgraph coproduct twice sums
over nested families of parts in two ways. Applied to the cograph, it sums over a set `M` of
pairwise disjoint proper renormalisation parts of `G` and such a set `K` for the contraction of `G`
by `M`. Applied to the subgraphs, it sums over a set `N` of pairwise disjoint proper renormalisation
parts of `G` and a set of pairwise disjoint renormalisation parts, possibly the whole graph, of each
member of `N`. This is the bijection of the two index sets that underlies coassociativity.

The corresponding summands agree up to isomorphism: see `nestedPartsCographIso` for the iterated
cograph and `nestedPartsPartIso` for the middle factor. -/
def nestedPartsEquiv (ω' : (M : {M // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) →
      Graph (Quot (G.restrict (⋃ γ ∈ M.val, E(γ))).Reachable) β → ℝ)
    (hω : ∀ M, IsContractedDegree ω G M.val (ω' M)) :
    (Σ M : {M // IsNormalForest ω G M ∧ M.PairwiseDisjoint id},
      {K // IsNormalForest (ω' M) (G.contract (⋃ γ ∈ M.val, E(γ))) K ∧ K.PairwiseDisjoint id}) ≃
    Σ N : {N // IsNormalForest ω G N ∧ N.PairwiseDisjoint id},
      (δ : N.val) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id} :=
  (Equiv.sigmaCongrRight fun M =>
    (contractPartsEquiv M.property.1 M.property.2 (hω M)).symm).trans <|
  Equiv.trans
    { toFun p := ⟨⟨p.2.val, p.2.property.1⟩,
        ⟨p.1.val, ⟨p.1.property.1.isZimmermannForest, p.1.property.2⟩, p.2.property.2⟩⟩
      invFun q := ⟨⟨q.2.val, q.2.property.1.1.isNormalForest fun hG => by
          obtain ⟨δ, hδ, hle⟩ := q.2.property.2 G hG
          exact (q.1.property.1.lt hδ).not_ge hle, q.2.property.1.2⟩,
        ⟨q.1.val, q.1.property, q.2.property.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (Equiv.sigmaCongrRight fun N =>
      refinementEquiv N.property.1.isZimmermannForest N.property.2)

section NestedPartsEquiv

variable {ω' : (M : {M // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) →
    Graph (Quot (G.restrict (⋃ γ ∈ M.val, E(γ))).Reachable) β → ℝ}
  (hω : ∀ M, IsContractedDegree ω G M.val (ω' M))

/-- The outer family consists of the preimages of the parts of the contraction and the members of
the inner family that lie in none of them. -/
@[simp]
theorem coe_nestedPartsEquiv_apply_fst (p : Σ M : {M // IsNormalForest ω G M ∧
      M.PairwiseDisjoint id}, {K // IsNormalForest (ω' M) (G.contract (⋃ γ ∈ M.val, E(γ))) K ∧
        K.PairwiseDisjoint id}) :
    (nestedPartsEquiv ω' hω p).1.val =
      G.contractPreimage (⋃ γ ∈ p.1.val, E(γ)) '' p.2.val ∪
        {γ ∈ p.1.val | ∀ κ ∈ p.2.val, ¬ γ ≤ G.contractPreimage (⋃ γ ∈ p.1.val, E(γ)) κ} := (rfl)

/-- The inner family is divided among the members of the outer family. -/
@[simp]
theorem coe_nestedPartsEquiv_apply_snd (p : Σ M : {M // IsNormalForest ω G M ∧
      M.PairwiseDisjoint id}, {K // IsNormalForest (ω' M) (G.contract (⋃ γ ∈ M.val, E(γ))) K ∧
        K.PairwiseDisjoint id}) (δ : (nestedPartsEquiv ω' hω p).1.val) :
    ((nestedPartsEquiv ω' hω p).2 δ).val = {γ ∈ p.1.val | γ ≤ δ} := (rfl)

/-- The inner family is the union of the families of parts of the members of the outer family. -/
@[simp]
theorem coe_nestedPartsEquiv_symm_apply_fst
    (q : Σ N : {N // IsNormalForest ω G N ∧ N.PairwiseDisjoint id},
      (δ : N.val) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) :
    ((nestedPartsEquiv ω' hω).symm q).1.val = ⋃ δ, (q.2 δ).val := (rfl)

/-- The parts of the contraction are the images of the members of the outer family outside the
inner family. -/
@[simp]
theorem coe_nestedPartsEquiv_symm_apply_snd
    (q : Σ N : {N // IsNormalForest ω G N ∧ N.PairwiseDisjoint id},
      (δ : N.val) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) :
    ((nestedPartsEquiv ω' hω).symm q).2.val =
      G.contractSubgraph (⋃ γ ∈ ((nestedPartsEquiv ω' hω).symm q).1.val, E(γ)) ''
        (q.1.val \ ((nestedPartsEquiv ω' hω).symm q).1.val) := (rfl)

end NestedPartsEquiv

/-- Contracting the inner family `M` and then the images of the members of the outer family `N`
outside `M` is isomorphic to contracting `N`: the cographs of the two iterations of the coproduct
agree. -/
def nestedPartsCographIso (G : Graph α β) (hMN : ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ) :
    Iso ((G.contract (⋃ γ ∈ M, E(γ))).contract
        (⋃ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M), E(κ)))
      (G.contract (⋃ δ ∈ N, E(δ))) :=
  G.contractContractIso (biUnion_edgeSet_union_contractSubgraph G hMN)

/-- Contracting in a member `δ` of the outer family the members of the inner family `M` inside `δ`
is isomorphic to the image of `δ` in the contraction of `G` by `M`: the middle factors of the two
iterations of the coproduct agree. If `δ` itself belongs to `M`, both are a bare vertex, which the
coproduct identifies with the unit. -/
noncomputable def nestedPartsPartIso (hM : IsZimmermannForest ω G M) (hδ : δ ≤ G)
    (hMδ : ∀ γ ∈ M, γ ≤ δ ∨ Disjoint γ δ) :
    Iso (δ.contract (⋃ γ ∈ {γ ∈ M | γ ≤ δ}, E(γ))) (G.contractSubgraph (⋃ γ ∈ M, E(γ)) δ) :=
  (GraphIso.contractIso (.refl δ) _ rfl).trans <|
    (GraphIso.contractIso (.refl δ) (⋃ γ ∈ M, E(γ)) (by
      simp only [Iso.mapEdgeSet_refl]
      ext e
      simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun ⟨⟨γ, hγ, he⟩, heδ⟩ => ⟨⟨γ, ⟨hγ, ?_⟩, he⟩, heδ⟩,
        fun ⟨⟨γ, hγ, he⟩, heδ⟩ => ⟨⟨γ, hγ.1, he⟩, heδ⟩⟩
      -- A member of `M` sharing a line with `δ` is not disjoint from `δ`.
      obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
      exact (hMδ γ hγ).resolve_right (not_disjoint_of_mem_mem hl.left_mem
        ((IsSubgraph.isLink_iff hδ heδ).mpr (hl.mono (hM.le hγ))).left_mem))).symm.trans <|
    contractSubgraphIso ((hM.isClosedSubgraph_restrict_iff hδ).mpr hMδ)

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
