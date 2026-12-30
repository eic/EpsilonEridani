/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Data.Set.Card
public import TauCeti.Order.NestedOrDisjoint
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Basic.Finite.Prod

/-!
# Finiteness and isomorphism transport of the subgraph lattice

A subgraph of `G` is determined by its vertex and edge sets, because its incidences are those of
`G`. Hence a graph with finitely many vertices and edges has finitely many subgraphs, and every
family of its subgraphs is finite. This is what makes sums over families of subgraphs, such as
the forests of a Feynman graph, finite sums. A proper subgraph of a finite graph has fewer
vertices and edges in total (`Graph.ncard_vertexSet_add_ncard_edgeSet_lt_of_lt`), which makes
recursion over proper subgraphs of finite graphs, such as the R-operation of renormalisation,
well founded.

Two banana graphs on the same two vertices are never disjoint, and one lies inside the other only
if its edge set does; so when neither edge set contains the other they overlap
(`Graph.not_nestedOrDisjoint_banana`), the basic example of overlapping subgraphs.

The subgraph order isomorphism of TauCeti transports arbitrary families of subgraphs,
including their disjointness and the union of their edge sets. Restricting to a specified
set of edges also gives an isomorphism of the two spanning restrictions.
Pass the graph isomorphism as the first argument to these transports, for example
`EpsilonEridani.GraphIso.subgraphFamilyEquiv f` for families of subgraphs and
`EpsilonEridani.GraphIso.restrictIso f F rfl` for spanning restrictions along `F` and its image.
-/

public section

namespace Graph

open Set

variable {α β : Type*} {G : Graph α β}

/-- A graph with finitely many vertices and edges has finitely many subgraphs. -/
theorem finite_Iic [Finite V(G)] [Finite E(G)] : (Iic G).Finite := by
  refine Finite.of_finite_image (f := fun H : Graph α β => (V(H), E(H)))
    (((toFinite V(G)).finite_subsets.prod (toFinite E(G)).finite_subsets).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    exact ⟨hH.vertexSet_mono, hH.edgeSet_mono⟩
  · intro H₁ hH₁ H₂ hH₂ h
    exact (Compatible.of_le_le hH₁ hH₂).ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- A subgraph of a graph with finitely many vertices has finitely many vertices. -/
theorem finite_vertexSet_of_le [Finite V(G)] {H : Graph α β} (h : H ≤ G) : Finite V(H) :=
  Finite.Set.subset V(G) h.vertexSet_mono

/-- A subgraph of a graph with finitely many edges has finitely many edges. -/
theorem finite_edgeSet_of_le [Finite E(G)] {H : Graph α β} (h : H ≤ G) : Finite E(H) :=
  Finite.Set.subset E(G) h.edgeSet_mono

/-- A proper subgraph of a finite graph has strictly fewer vertices and edges in total. -/
theorem ncard_vertexSet_add_ncard_edgeSet_lt_of_lt [Finite V(G)] [Finite E(G)] {H : Graph α β}
    (h : H < G) : V(H).ncard + E(H).ncard < V(G).ncard + E(G).ncard := by
  have hV := ncard_le_ncard h.le.vertexSet_mono
  have hE := ncard_le_ncard h.le.edgeSet_mono
  rcases vertexSet_ssubset_or_edgeSet_ssubset_of_lt h with h | h <;>
    have := ncard_lt_ncard h <;> omega

/-- Compatible graphs that share an edge are not disjoint. -/
theorem Compatible.not_disjoint_of_mem_edgeSet {H : Graph α β} {e : β} (h : G.Compatible H)
    (heG : e ∈ E(G)) (heH : e ∈ E(H)) : ¬ Disjoint G H := by
  obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet heG
  exact not_disjoint_of_mem_mem hl.left_mem (hl.of_compatible h heH).left_mem

/-- Two sets of parallel lines between the same two vertices, neither contained in the other,
overlap: they share the two vertices, and each has a line the other lacks. -/
theorem not_nestedOrDisjoint_banana {u v : α} {S T : Set β} (hST : ¬ S ⊆ T) (hTS : ¬ T ⊆ S) :
    ¬ TauCeti.NestedOrDisjoint (banana u v S) (banana u v T) := by
  rw [TauCeti.nestedOrDisjoint_def]
  rintro (h | h | h)
  · exact hST (by simpa using h.edgeSet_mono)
  · exact hTS (by simpa using h.edgeSet_mono)
  · exact not_disjoint_of_mem_mem (x := u) (by simp) (by simp) h

end Graph

namespace EpsilonEridani.GraphIso

open Set _root_.Graph _root_.Graph.Iso

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

-- Rewrite before `Graph.disjoint_iff` turns graph disjointness into vertex-set disjointness.
/-- Isomorphism transport of subgraphs preserves and reflects vertex-disjointness. -/
@[simp↓, grind =]
theorem disjoint_mapSubgraph_iff (f : Iso G H) (S T : Set.Iic G) :
    Disjoint (f.mapSubgraph S) (f.mapSubgraph T) ↔ Disjoint S.val T.val := by
  simpa only [Set.Iic.disjoint_iff, coe_subgraphOrderIso_apply] using
    disjoint_map_orderIso_iff f.subgraphOrderIso (a := S) (b := T)

/-- Isomorphism from a subgraph to any graph equal to its transported image. -/
def subgraphIsoOfEq (f : Iso G H) (S : Iic G) {T : Graph α' β'}
    (h : f.mapSubgraph S = T) : Iso S.val T :=
  h ▸ f.subgraphIso S

/-- Transport to an equal image sends a subgraph vertex to its image in the ambient graph. -/
@[simp]
theorem coe_subgraphIsoOfEq_vertexEquiv_apply (f : Iso G H)
    (S : Iic G) {T : Graph α' β'} (h : f.mapSubgraph S = T) (x : V(S.val)) :
    ((subgraphIsoOfEq f S h).vertexEquiv x : α') =
      f.vertexEquiv ⟨x, S.property.vertexSet_mono x.property⟩ := by
  subst T
  exact f.coe_subgraphIso_vertexEquiv_apply S x

/-- The inverse transport to an equal image acts by the ambient inverse vertex equivalence. -/
@[simp]
theorem coe_subgraphIsoOfEq_vertexEquiv_symm_apply (f : Iso G H)
    (S : Iic G) {T : Graph α' β'} (h : f.mapSubgraph S = T) (x : V(T)) :
    ((subgraphIsoOfEq f S h).vertexEquiv.symm x : α) =
      f.vertexEquiv.symm ⟨x, ((le_of_eq h.symm).trans (f.mapSubgraph_le S)).vertexSet_mono
        x.property⟩ := by
  subst T
  exact f.coe_subgraphIso_vertexEquiv_symm_apply S x

/-- Transport to an equal image sends a subgraph edge to its image in the ambient graph. -/
@[simp]
theorem coe_subgraphIsoOfEq_edgeEquiv_apply (f : Iso G H)
    (S : Iic G) {T : Graph α' β'} (h : f.mapSubgraph S = T) (e : E(S.val)) :
    ((subgraphIsoOfEq f S h).edgeEquiv e : β') =
      f.edgeEquiv ⟨e, S.property.edgeSet_mono e.property⟩ := by
  subst T
  exact f.coe_subgraphIso_edgeEquiv_apply S e

/-- The inverse transport to an equal image acts by the ambient inverse edge equivalence. -/
@[simp]
theorem coe_subgraphIsoOfEq_edgeEquiv_symm_apply (f : Iso G H)
    (S : Iic G) {T : Graph α' β'} (h : f.mapSubgraph S = T) (e : E(T)) :
    ((subgraphIsoOfEq f S h).edgeEquiv.symm e : β) =
      f.edgeEquiv.symm ⟨e, ((le_of_eq h.symm).trans (f.mapSubgraph_le S)).edgeSet_mono
        e.property⟩ := by
  subst T
  exact f.coe_subgraphIso_edgeEquiv_symm_apply S e

/-- The isomorphism of spanning restrictions to corresponding sets of edges. -/
def restrictIso (f : Iso G H) (F : Set β) {F' : Set β'} (h : f.mapEdgeSet F = F') :
    Iso (G.restrict F) (H.restrict F') :=
  subgraphIsoOfEq f ⟨G.restrict F, restrict_le⟩
    (by rw [mapSubgraph_restrict_self, h])

/-- The isomorphism of spanning restrictions acts on vertices as the original isomorphism. -/
@[simp]
theorem coe_restrictIso_vertexEquiv_apply (f : Iso G H) (F : Set β) {F' : Set β'}
    (h : f.mapEdgeSet F = F') (x : V(G.restrict F)) :
    ((restrictIso f F h).vertexEquiv x : α') =
      f.vertexEquiv ⟨x, restrict_le.vertexSet_mono x.property⟩ :=
  coe_subgraphIsoOfEq_vertexEquiv_apply f ⟨G.restrict F, restrict_le⟩ _ x

/-- The inverse restriction isomorphism acts on vertices as the original inverse. -/
@[simp]
theorem coe_restrictIso_vertexEquiv_symm_apply (f : Iso G H) (F : Set β) {F' : Set β'}
    (h : f.mapEdgeSet F = F') (x : V(H.restrict F')) :
    ((restrictIso f F h).vertexEquiv.symm x : α) =
      f.vertexEquiv.symm ⟨x, restrict_le.vertexSet_mono x.property⟩ :=
  coe_subgraphIsoOfEq_vertexEquiv_symm_apply f ⟨G.restrict F, restrict_le⟩ _ x

/-- The isomorphism of spanning restrictions acts on edges as the original isomorphism. -/
@[simp]
theorem coe_restrictIso_edgeEquiv_apply (f : Iso G H) (F : Set β) {F' : Set β'}
    (h : f.mapEdgeSet F = F') (e : E(G.restrict F)) :
    ((restrictIso f F h).edgeEquiv e : β') =
      f.edgeEquiv ⟨e, restrict_le.edgeSet_mono e.property⟩ :=
  coe_subgraphIsoOfEq_edgeEquiv_apply f ⟨G.restrict F, restrict_le⟩ _ e

/-- The inverse restriction isomorphism acts on edges as the original inverse. -/
@[simp]
theorem coe_restrictIso_edgeEquiv_symm_apply (f : Iso G H) (F : Set β) {F' : Set β'}
    (h : f.mapEdgeSet F = F') (e : E(H.restrict F')) :
    ((restrictIso f F h).edgeEquiv.symm e : β) =
      f.edgeEquiv.symm ⟨e, restrict_le.edgeSet_mono e.property⟩ :=
  coe_subgraphIsoOfEq_edgeEquiv_symm_apply f ⟨G.restrict F, restrict_le⟩ _ e

/-- An isomorphism transports families of subgraphs by its subgraph order isomorphism. -/
def subgraphFamilyEquiv (f : Iso G H) :
    {M : Set (Graph α β) // M ⊆ Iic G} ≃ {M : Set (Graph α' β') // M ⊆ Iic H} :=
  (Equiv.Set.powerset (Iic G)).trans
    (f.subgraphOrderIso.toEquiv.setCongr.trans (Equiv.Set.powerset (Iic H)).symm)

/-- The subgraphs in a transported family are the images of the original members. -/
@[simp, grind =]
theorem coe_subgraphFamilyEquiv_apply (f : Iso G H) (M : {M : Set (Graph α β) // M ⊆ Iic G}) :
    (subgraphFamilyEquiv f M).val = f.mapSubgraph '' (Subtype.val ⁻¹' M.val) := by
  -- The powerset equivalence has no application lemmas, so unfold it for its preimage and image.
  change Subtype.val '' (f.subgraphOrderIso.toEquiv.setCongr (Subtype.val ⁻¹' M.val)) = _
  simp only [Equiv.setCongr_apply, OrderIso.coe_toEquiv, Set.image_image,
    coe_subgraphOrderIso_apply]

/-- Inverse family transport takes the image of the family under inverse subgraph transport. -/
@[simp]
theorem coe_subgraphFamilyEquiv_symm_apply (f : Iso G H)
    (M : {M : Set (Graph α' β') // M ⊆ Iic H}) :
    ((subgraphFamilyEquiv f).symm M).val = f.symm.mapSubgraph '' (Subtype.val ⁻¹' M.val) := by
  -- The inverse calculation uses the same powerset equivalence on the other family.
  change Subtype.val '' (f.subgraphOrderIso.toEquiv.setCongr.symm (Subtype.val ⁻¹' M.val)) = _
  simp only [Equiv.setCongr_symm_apply, OrderIso.coe_symm_toEquiv, Set.image_image,
    coe_subgraphOrderIso_symm_apply]

/-- Membership of a transported subgraph in the transported family is equivalent to membership
in the original family. -/
@[simp↓]
theorem mapSubgraph_mem_subgraphFamilyEquiv_iff (f : Iso G H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G}) (S : Iic G) :
    f.mapSubgraph S ∈ (subgraphFamilyEquiv f M).val ↔ S.val ∈ M.val := by
  rw [coe_subgraphFamilyEquiv_apply]
  simp [f.mapSubgraph_inj]

/-- The bijection on members of an isomorphism-transported family of subgraphs. -/
def subgraphFamilyMemberEquiv (f : Iso G H) (M : {M : Set (Graph α β) // M ⊆ Iic G}) :
    M.val ≃ (subgraphFamilyEquiv f M).val :=
  (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ Iic G)) (fun {_} h => M.property h)).symm.trans
    ((f.subgraphOrderIso.toEquiv.subtypeEquiv (fun S => by
      simpa only [OrderIso.coe_toEquiv, coe_subgraphOrderIso_apply] using
        (mapSubgraph_mem_subgraphFamilyEquiv_iff f M S).symm)).trans
      (Equiv.subtypeSubtypeEquivSubtype (fun {_} h => (subgraphFamilyEquiv f M).property h)))

/-- The bijection of family members acts by subgraph transport. -/
@[simp]
theorem coe_subgraphFamilyMemberEquiv_apply (f : Iso G H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G}) (S : M.val) :
    (subgraphFamilyMemberEquiv f M S).val = f.mapSubgraph ⟨S, M.property S.property⟩ := by
  simp [subgraphFamilyMemberEquiv, Subtype.ext_iff]

/-- The inverse member bijection acts by inverse subgraph transport. -/
@[simp]
theorem coe_subgraphFamilyMemberEquiv_symm_apply (f : Iso G H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G}) (T : (subgraphFamilyEquiv f M).val) :
    ((subgraphFamilyMemberEquiv f M).symm T).val =
      f.symm.mapSubgraph ⟨T, (subgraphFamilyEquiv f M).property T.property⟩ := by
  simp [subgraphFamilyMemberEquiv, Subtype.ext_iff]

/-- Transporting a family preserves pairwise relations that are equivalent on corresponding
distinct subgraphs. -/
theorem pairwise_subgraphFamilyEquiv_iff (f : Iso G H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G})
    {r : Graph α β → Graph α β → Prop} {r' : Graph α' β' → Graph α' β' → Prop}
    (hr : ∀ S T : M.val, S ≠ T →
      (r' (f.mapSubgraph ⟨S, M.property S.property⟩) (f.mapSubgraph ⟨T, M.property T.property⟩) ↔
        r S.val T.val)) :
    (subgraphFamilyEquiv f M).val.Pairwise r' ↔ M.val.Pairwise r := by
  rw [← pairwise_subtype_iff_pairwise_set, ← pairwise_subtype_iff_pairwise_set]
  unfold Pairwise
  let e := subgraphFamilyMemberEquiv f M
  refine (e.forall₂_congr e ?_).symm
  intro S T
  simp only [Ne, e, Equiv.apply_eq_iff_eq, coe_subgraphFamilyMemberEquiv_apply]
  exact forall_congr' fun hne => (hr S T hne).symm

-- Rewrite the entire union before `coe_subgraphFamilyEquiv_apply` expands the family.
/-- Transport commutes with taking the union of the edge sets of a family. -/
@[simp↓]
theorem biUnion_edgeSet_subgraphFamilyEquiv (f : Iso G H)
    (M : {M : Set (Graph α β) // M ⊆ Iic G}) :
    (⋃ δ ∈ (subgraphFamilyEquiv f M).val, E(δ)) = f.mapEdgeSet (⋃ γ ∈ M.val, E(γ)) := by
  have hmap (S : Set β) :
      f.mapEdgeSet S = (fun e : E(G) => (f.edgeEquiv e : β')) '' (Subtype.val ⁻¹' S) := by
    ext e
    simp only [mem_mapEdgeSet_iff_exists, mem_image, mem_preimage]
  have hfamily : Subtype.val '' ((Subtype.val : Iic G → Graph α β) ⁻¹' M.val) = M.val := by
    apply image_preimage_eq_of_subset
    simpa only [Subtype.range_coe] using M.property
  rw [coe_subgraphFamilyEquiv_apply, biUnion_image]
  simp_rw [edgeSet_mapSubgraph, hmap]
  rw [← image_iUnion₂, ← preimage_iUnion₂, ← biUnion_image, hfamily]

end EpsilonEridani.GraphIso
