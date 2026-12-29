/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Basic
public import EpsilonEridani.Mathematics.Graph.Contract

/-!
# Transport of forests and coproduct indices under graph isomorphisms

The subgraph coproduct of Connes and Kreimer sums over sets of pairwise disjoint proper
renormalisation parts. An isomorphism of the underlying multigraphs that preserves the
nonnegative-degree test on subgraphs gives a bijection of these index sets, which restricts to
the nonempty indices of the reduced coproduct. The individual parts are isomorphic by
restriction, and the graph contracted along the union of their edges
is isomorphic to the corresponding contracted graph on the target side. These are the
combinatorial ingredients of invariance of the sum under relabelling.

The same transport preserves general Zimmermann forests and normal forests, including nested
parts. The degree functions are explicit, as they can depend on field and vertex labels.

## References

* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2.
-/

public section

open Set Graph
open scoped Graph

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
  {ω : Graph α β → ℝ} {ω' : Graph α' β' → ℝ}

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

/-- Isomorphism transport preserves and reflects Zimmermann forests, including nested parts. -/
theorem isZimmermannForest_subgraphFamilyEquiv_iff (f : G.Iso H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G})
    (hω : ∀ S : Iic G, S.val ∈ M.val → (0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)) :
    IsZimmermannForest ω' H (GraphIso.subgraphFamilyEquiv f M).val ↔
      IsZimmermannForest ω G M.val := by
  rw [isZimmermannForest_iff, isZimmermannForest_iff]
  refine and_congr ?_ (GraphIso.pairwise_subgraphFamilyEquiv_iff f M fun S T _ => ?_)
  · simpa only [SetCoe.forall] using ((GraphIso.subgraphFamilyMemberEquiv f M).forall_congr
      (p := fun S => IsRenormalizationPart ω G S.val)
      (q := fun T => IsRenormalizationPart ω' H T.val) fun S => by
        rw [GraphIso.coe_subgraphFamilyMemberEquiv_apply f]
        let T : Iic G := ⟨S, M.property S.property⟩
        exact (isRenormalizationPart_mapSubgraph_iff f T (hω T S.property)).symm).symm
  · simp only [TauCeti.nestedOrDisjoint_def, f.mapSubgraph_le_mapSubgraph_iff,
      GraphIso.disjoint_mapSubgraph_iff f, Subtype.mk_le_mk]

/-- Isomorphism transport preserves and reflects normal forests, since it sends the ambient
graph to the ambient graph. -/
theorem isNormalForest_subgraphFamilyEquiv_iff (f : G.Iso H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G})
    (hω : ∀ S : Iic G, S.val ∈ M.val → (0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)) :
    IsNormalForest ω' H (GraphIso.subgraphFamilyEquiv f M).val ↔ IsNormalForest ω G M.val := by
  have htop : H ∈ (GraphIso.subgraphFamilyEquiv f M).val ↔ G ∈ M.val := by
    simpa only [f.mapSubgraph_top, Iic.coe_top] using
      GraphIso.mapSubgraph_mem_subgraphFamilyEquiv_iff f M ⊤
  simpa only [isNormalForest_iff] using
    and_congr (isZimmermannForest_subgraphFamilyEquiv_iff f M hω) (not_congr htop)

/-- An isomorphism preserving superficial divergence on subgraphs bijects the families of
pairwise disjoint proper renormalisation parts. The empty family is included. -/
def disjointPartsEquiv (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val) :
    {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id} ≃
    {M : Set (Graph α' β') // IsNormalForest ω' H M ∧ M.PairwiseDisjoint id} :=
  (Equiv.subtypeSubtypeEquivSubtype (p := (· ⊆ Iic G))
    (fun {_} h => h.1.isZimmermannForest.subset_Iic)).symm.trans
    (((GraphIso.subgraphFamilyEquiv f).subtypeEquiv (fun M => by
      refine (and_congr (isNormalForest_subgraphFamilyEquiv_iff f M fun S _ => hω S) ?_).symm
      unfold Set.PairwiseDisjoint
      exact GraphIso.pairwise_subgraphFamilyEquiv_iff f M
        (r := Function.onFun Disjoint id) (r' := Function.onFun Disjoint id) fun S T _ =>
          GraphIso.disjoint_mapSubgraph_iff f ⟨S, M.property S.property⟩
            ⟨T, M.property T.property⟩)).trans
      (Equiv.subtypeSubtypeEquivSubtype (fun {_} h => h.1.isZimmermannForest.subset_Iic)))

private theorem coe_disjointPartsEquiv_eq (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    (disjointPartsEquiv f hω M).val =
      (GraphIso.subgraphFamilyEquiv f
        ⟨M.val, M.property.1.isZimmermannForest.subset_Iic⟩).val := by
  simp [disjointPartsEquiv]

/-- The bijection of coproduct indices transports each individual renormalisation part. -/
@[simp, grind =]
theorem coe_disjointPartsEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    (disjointPartsEquiv f hω M).val = f.mapSubgraph '' (Subtype.val ⁻¹' M.val) := by
  rw [coe_disjointPartsEquiv_eq, GraphIso.coe_subgraphFamilyEquiv_apply f]

/-- Inverse transport of coproduct indices maps each renormalisation part back. -/
@[simp]
theorem coe_disjointPartsEquiv_symm_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α' β') // IsNormalForest ω' H M ∧ M.PairwiseDisjoint id}) :
    ((disjointPartsEquiv f hω).symm M).val = f.symm.mapSubgraph '' (Subtype.val ⁻¹' M.val) := by
  simp [disjointPartsEquiv]

/-- The bijection on the individual parts in a coproduct index, used to transport the product
of their graph classes. -/
def disjointPartsMemberEquiv (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    M.val ≃ (disjointPartsEquiv f hω M).val :=
  (GraphIso.subgraphFamilyMemberEquiv f
    ⟨M.val, M.property.1.isZimmermannForest.subset_Iic⟩).trans
    (Set.equivOfEq (coe_disjointPartsEquiv_eq f hω M).symm)

/-- Individual parts in the transported index are the isomorphic images of the original parts. -/
@[simp]
theorem coe_disjointPartsMemberEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) (S : M.val) :
    (disjointPartsMemberEquiv f hω M S).val =
      f.mapSubgraph ⟨S.val, M.property.1.isZimmermannForest.subset_Iic S.property⟩ := by
  simp [disjointPartsMemberEquiv]

/-- The inverse member bijection maps an individual part back by inverse subgraph transport. -/
@[simp]
theorem coe_disjointPartsMemberEquiv_symm_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id})
    (T : (disjointPartsEquiv f hω M).val) :
    ((disjointPartsMemberEquiv f hω M).symm T).val = f.symm.mapSubgraph
      ⟨T, (disjointPartsEquiv f hω M).property.1.isZimmermannForest.subset_Iic T.property⟩ := by
  simp [disjointPartsMemberEquiv]

/-- The family bijection preserves the nonempty indices of the reduced coproduct. -/
@[simp↓]
theorem disjointPartsEquiv_nonempty_iff (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    (disjointPartsEquiv f hω M).val.Nonempty ↔ M.val.Nonempty := by
  rw [← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact (disjointPartsMemberEquiv f hω M).symm.nonempty_congr

/-- Restrict the family bijection to the nonempty indices of the reduced coproduct. -/
def disjointPartsNonemptyEquiv (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val) :
    {M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id} // M.val.Nonempty} ≃
    {M : {M : Set (Graph α' β') // IsNormalForest ω' H M ∧ M.PairwiseDisjoint id} //
      M.val.Nonempty} :=
  (disjointPartsEquiv f hω).subtypeEquiv fun M => (disjointPartsEquiv_nonempty_iff f hω M).symm

/-- The underlying family of a transported nonempty index is given by `disjointPartsEquiv`. -/
@[simp]
theorem coe_disjointPartsNonemptyEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id} //
      M.val.Nonempty}) :
    (disjointPartsNonemptyEquiv f hω M).val = disjointPartsEquiv f hω M.val := by
  simp only [disjointPartsNonemptyEquiv, Equiv.subtypeEquiv_apply]

/-- The inverse on nonempty indices acts by the inverse of `disjointPartsEquiv`. -/
@[simp]
theorem coe_disjointPartsNonemptyEquiv_symm_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : {M : Set (Graph α' β') // IsNormalForest ω' H M ∧ M.PairwiseDisjoint id} //
      M.val.Nonempty}) :
    ((disjointPartsNonemptyEquiv f hω).symm M).val = (disjointPartsEquiv f hω).symm M.val := by
  simp only [disjointPartsNonemptyEquiv, Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply]

-- Rewrite the entire union before `coe_disjointPartsEquiv_apply` expands the family.
/-- Transporting a coproduct index maps the union of its parts' edge sets. -/
@[simp↓]
theorem biUnion_edgeSet_disjointPartsEquiv (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    (⋃ δ ∈ (disjointPartsEquiv f hω M).val, E(δ)) = f.mapEdgeSet (⋃ γ ∈ M.val, E(γ)) := by
  rw [coe_disjointPartsEquiv_eq, GraphIso.biUnion_edgeSet_subgraphFamilyEquiv]

end EpsilonEridani.QFT.PerturbationTheory.Renormalization

namespace EpsilonEridani.Graph.Iso

open EpsilonEridani QFT.PerturbationTheory.Renormalization

/-- The contractions corresponding to two transported coproduct indices are isomorphic. -/
noncomputable def disjointPartsContractIso (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) :
    Iso (G.contract (⋃ γ ∈ M.val, E(γ)))
      (H.contract (⋃ δ ∈ (disjointPartsEquiv f hω M).val, E(δ))) :=
  f.contractIso _ (biUnion_edgeSet_disjointPartsEquiv f hω M).symm

/-- The cograph isomorphism sends the class of each vertex to the class of its image. -/
@[simp]
theorem disjointPartsContractIso_vertexEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id}) (x : V(G)) :
    (f.disjointPartsContractIso hω M).vertexEquiv
      (G.contractVertexMap (⋃ γ ∈ M.val, E(γ)) x) =
        H.contractVertexMap (⋃ δ ∈ (disjointPartsEquiv f hω M).val, E(δ))
          (f.vertexEquiv x) := by
  rw [disjointPartsContractIso, f.contractIso_vertexEquiv,
    f.contractIsoVertexEquiv_apply]

/-- The cograph isomorphism transports surviving edges by the original edge equivalence. -/
@[simp]
theorem coe_disjointPartsContractIso_edgeEquiv_apply (f : G.Iso H)
    (hω : ∀ S : Iic G, 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val)
    (M : {M : Set (Graph α β) // IsNormalForest ω G M ∧ M.PairwiseDisjoint id})
    (e : E(G.contract (⋃ γ ∈ M.val, E(γ)))) :
    ((f.disjointPartsContractIso hω M).edgeEquiv e).val =
      f.edgeEquiv (contractEdgeEmbedding G (⋃ γ ∈ M.val, E(γ)) e) := by
  rw [disjointPartsContractIso, f.contractIso_edgeEquiv,
    f.coe_contractIsoEdgeEquiv_apply]

end EpsilonEridani.Graph.Iso
