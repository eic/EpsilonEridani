/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Basic
public import EpsilonEridani.Mathematics.Graph.Contract
public import EpsilonEridani.Mathematics.Graph.Subgraph

/-!
# Transport of coproduct indices under graph isomorphisms

The subgraph coproduct of Connes and Kreimer sums over sets of pairwise disjoint proper
renormalisation parts. An isomorphism of the underlying multigraphs that preserves the
nonnegative-degree test on subgraphs gives a bijection of these index sets. The individual
parts are isomorphic by restriction, and the graph contracted along the union of their edges
is isomorphic to the corresponding contracted graph on the target side. These are the
combinatorial ingredients of invariance of the sum under relabelling.

The degree functions are explicit, as they can depend on field and vertex labels.

## References

* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2.
-/

public section

open Set Graph
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
  {ω : Graph α β → ℝ} {ω' : Graph α' β' → ℝ}

/-- The subgraph family equivalence preserves and reflects the conditions for a coproduct
index, including properness of each renormalisation part and pairwise disjointness. -/
theorem isNormalForest_and_pairwiseDisjoint_subgraphFamilyEquiv_iff (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // M ⊆ Iic G}) :
    (IsNormalForest ω' H (f.subgraphFamilyEquiv M).val ∧
      (f.subgraphFamilyEquiv M).val.PairwiseDisjoint id) ↔
    (IsNormalForest ω G M.val ∧ M.val.PairwiseDisjoint id) := by
  simp only [isNormalForest_and_pairwiseDisjoint_iff]
  constructor
  · intro ⟨hparts, hdisj⟩
    refine ⟨fun γ hγ => ?_, fun γ hγ δ hδ hne => ?_⟩
    · let S : Iic G := ⟨γ, M.property hγ⟩
      have h := hparts (f.mapSubgraph S) ((f.mapSubgraph_mem_subgraphFamilyEquiv_iff M S).mpr hγ)
      exact ⟨(isRenormalizationPart_mapSubgraph_iff f S (hω S)).mp h.1,
        (f.mapSubgraph_lt_iff S).mp h.2⟩
    · let S : Iic G := ⟨γ, M.property hγ⟩
      let T : Iic G := ⟨δ, M.property hδ⟩
      exact (f.mapSubgraph_disjoint_iff S T).mp
        (hdisj ((f.mapSubgraph_mem_subgraphFamilyEquiv_iff M S).mpr hγ)
          ((f.mapSubgraph_mem_subgraphFamilyEquiv_iff M T).mpr hδ)
          (fun h => hne (congrArg Subtype.val ((f.mapSubgraph_inj S T).mp h))))
  · intro ⟨hparts, hdisj⟩
    rw [f.coe_subgraphFamilyEquiv_apply]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      have h := hparts S.val hS
      exact ⟨(isRenormalizationPart_mapSubgraph_iff f S (hω S)).mpr h.1,
        (f.mapSubgraph_lt_iff S).mpr h.2⟩
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
      exact (f.mapSubgraph_disjoint_iff S T).mpr
        (hdisj hS hT (fun h => hne (congrArg f.mapSubgraph (Subtype.ext h))))

/-- An isomorphism preserving superficial divergence on subgraphs bijects the families of
pairwise disjoint proper renormalisation parts. The empty family is included. -/
def disjointPartsEquiv (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val) :
    {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id} ≃
    {M : Set (Graph α' β') // IsNormalForest ω' H M ∧ M.PairwiseDisjoint id} :=
  (Equiv.subtypeSubtypeEquivSubtype (p := (· ⊆ Iic G))
    (fun {_} h _ hγ => h.1.isZimmermannForest.le hγ)).symm.trans
    ((f.subgraphFamilyEquiv.subtypeEquiv (fun M =>
      (isNormalForest_and_pairwiseDisjoint_subgraphFamilyEquiv_iff f hω M).symm)).trans
      (Equiv.subtypeSubtypeEquivSubtype (fun {_} h _ hγ =>
        h.1.isZimmermannForest.le hγ)))

/-- The bijection of coproduct indices transports each individual renormalisation part. -/
theorem coe_disjointPartsEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    (disjointPartsEquiv f hω M).val = f.mapSubgraph '' (Subtype.val ⁻¹' M.val) :=
  f.coe_subgraphFamilyEquiv_apply ⟨M.val, fun _ h => M.property.1.isZimmermannForest.le h⟩

/-- The bijection on the individual parts in a coproduct index, used to transport the product
of their graph classes. -/
def disjointPartsMemberEquiv (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    M.val ≃ (disjointPartsEquiv f hω M).val :=
  f.subgraphFamilyMemberEquiv ⟨M.val, fun _ h => M.property.1.isZimmermannForest.le h⟩

/-- Individual parts in the transported index are the isomorphic images of the original parts. -/
@[simp]
theorem coe_disjointPartsMemberEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) (S : M.val) :
    (disjointPartsMemberEquiv f hω M S).val =
      f.mapSubgraph ⟨S.val, M.property.1.isZimmermannForest.le S.property⟩ := by
  rw [disjointPartsMemberEquiv]
  exact f.coe_subgraphFamilyMemberEquiv_apply
    ⟨M.val, fun _ h => M.property.1.isZimmermannForest.le h⟩ S

/-- The family bijection preserves the nonempty indices of the reduced coproduct. -/
@[simp]
theorem disjointPartsEquiv_nonempty_iff (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    (disjointPartsEquiv f hω M).val.Nonempty ↔ M.val.Nonempty := by
  rw [← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact (disjointPartsMemberEquiv f hω M).symm.nonempty_congr

/-- The contractions corresponding to two transported coproduct indices are isomorphic. -/
noncomputable def disjointPartsContractIso (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    Iso (G.contract (⋃ γ ∈ M.val, E(γ)))
      (H.contract (⋃ δ ∈ (disjointPartsEquiv f hω M).val, E(δ))) := by
  have h := f.biUnion_edgeSet_subgraphFamilyEquiv
    ⟨M.val, fun _ h => M.property.1.isZimmermannForest.le h⟩
  rw [coe_disjointPartsEquiv_apply, ← f.coe_subgraphFamilyEquiv_apply
    ⟨M.val, fun _ h => M.property.1.isZimmermannForest.le h⟩, h]
  exact f.contractIso _

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
