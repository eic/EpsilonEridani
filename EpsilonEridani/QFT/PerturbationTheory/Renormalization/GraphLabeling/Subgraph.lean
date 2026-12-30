/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Isomorphism
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
import EpsilonEridani.Mathematics.Data.Finset.Subset
import EpsilonEridani.Mathematics.Data.Multiset.Bind
import EpsilonEridani.Mathematics.Data.Multiset.Filter
import EpsilonEridani.Mathematics.Data.Sym.Sym2
import EpsilonEridani.Mathematics.Graph.Component
import EpsilonEridani.Mathematics.Logic.Embedding.Set
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Multiset.Fintype

/-!
# Inherited labels and power counting for subgraphs

A subgraph inherits the interaction vertices and internal line labels of its ambient graph.
Its external legs are the ambient external legs at retained vertices and the ends of omitted
internal lines at those vertices. An omitted line with both ends retained contributes two
legs, including when those ends carry identical labels. Relabelling preserves the index of
each repeated label. Nested restriction recovers the index of an intermediate leg or
preserves the index of a newly exposed end.

This construction preserves vertex compatibility and the propagator-power relation. It lets
one test a connected subgraph for superficial divergence using the field content on its
boundary and the original interaction vertices. The boundary is a half-edge adaptation of
Connes and Kreimer, *Commun. Math. Phys.* **210** (2000), §2. Their convention counts an
omitted line with both ends retained as one external line. Here each retained end is a leg.
-/

public section

open Graph Set Finset
open scoped BigOperators

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling

variable {F α β L : Type*} {T : TheoryDatum F} {G K : Graph α β}
variable (g : GraphLabeling T G L) (attach : L → V(G))

open Classical in
/-- The boundary collects ambient legs and ends of lines outside `E(K)` at vertices in
`V(K)`, tagged by their ambient source. Equal labels from the same line occur twice when
both ends carry that label. -/
noncomputable abbrev subgraphTaggedLegLabels [Fintype E(G)] [Fintype L] (K : Graph α β) :
    Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
  g.taggedLegLabelsOn attach E(K) {v | (v : α) ∈ V(K)}

open Classical in
/-- The subgraph's legs are occurrences of the tagged boundary labels. -/
noncomputable abbrev SubgraphLeg [Fintype E(G)] [Fintype L] (K : Graph α β) :=
  (g.subgraphTaggedLegLabels attach K).ToType

/-- The ambient external leg or omitted internal line that supplies this occurrence. -/
def SubgraphLeg.source {g : GraphLabeling T G L} {attach : L → V(G)} [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) : L ⊕ E(G) :=
  l.1.1

/-- The retained ambient vertex and the field of this occurrence. -/
def SubgraphLeg.label {g : GraphLabeling T G L} {attach : L → V(G)} [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) : V(G) × F :=
  l.1.2

/-- The zero-based index among copies of the same tagged label. -/
def SubgraphLeg.index {g : GraphLabeling T G L} {attach : L → V(G)} [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) : ℕ :=
  l.2.val

open Classical in
/-- The index of a boundary occurrence is less than the multiplicity of its tagged label. -/
theorem SubgraphLeg.index_lt_count {g : GraphLabeling T G L}
    {attach : L → V(G)} [Fintype E(G)] [Fintype L] (l : g.SubgraphLeg attach K) :
    l.index < (g.subgraphTaggedLegLabels attach K).count (l.source, l.label) :=
  Fin.isLt l.2

open Classical in
/-- Boundary occurrences are determined by their source, label, and index. -/
@[ext]
theorem SubgraphLeg.ext {g : GraphLabeling T G L} {attach : L → V(G)}
    [Fintype E(G)] [Fintype L] {l r : g.SubgraphLeg attach K}
    (hs : l.source = r.source) (hl : l.label = r.label) (hi : l.index = r.index) : l = r := by
  exact (Multiset.coeEmbedding _).injective (Prod.ext (Prod.ext hs hl) hi)

/-- Coercing an occurrence to its tagged label gives its source and label. -/
theorem SubgraphLeg.source_label_eq_coe {g : GraphLabeling T G L}
    {attach : L → V(G)} [Fintype E(G)] [Fintype L] (l : g.SubgraphLeg attach K) :
    (l.source, l.label) = (l : (L ⊕ E(G)) × (V(G) × F)) := (rfl)

open Classical in
/-- The source and label of a boundary occurrence belong to the tagged boundary multiset. -/
theorem SubgraphLeg.source_label_mem {g : GraphLabeling T G L}
    {attach : L → V(G)} [Fintype E(G)] [Fintype L] (l : g.SubgraphLeg attach K) :
    (l.source, l.label) ∈ g.subgraphTaggedLegLabels attach K := by
  rw [l.source_label_eq_coe]
  exact Multiset.coe_mem

open Classical in
/-- A boundary occurrence supplied by an ambient leg has index zero. -/
theorem SubgraphLeg.index_eq_zero_of_source_eq_inl {g : GraphLabeling T G L}
    {attach : L → V(G)} [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) {a : L} (ha : l.source = Sum.inl a) : l.index = 0 := by
  have hm := (g.inl_mem_taggedLegLabelsOn attach E(K) {v | (v : α) ∈ V(K)}).mp
    (ha ▸ l.source_label_mem)
  have hi : l.index < (g.subgraphTaggedLegLabels attach K).count (l.source, l.label) :=
    l.index_lt_count
  have hv : (attach a : α) ∈ V(K) :=
    congrArg (fun p : V(G) × F => (p.1 : α) ∈ V(K)) hm.1 ▸ hm.2
  rw [ha, hm.1, g.count_inl_taggedLegLabelsOn attach E(K) {v | (v : α) ∈ V(K)} a hv] at hi
  omega

open Classical in
/-- The index of a constructed occurrence is its supplied index. -/
@[simp]
theorem SubgraphLeg.index_mkToType [Fintype E(G)] [Fintype L]
    (p : (L ⊕ E(G)) × (V(G) × F)) (i : Fin ((g.subgraphTaggedLegLabels attach K).count p)) :
    SubgraphLeg.index (g := g) (attach := attach) (K := K)
      ((g.subgraphTaggedLegLabels attach K).mkToType p i) = i.val := (rfl)

open Classical in
/-- The source of a constructed occurrence is its tag. -/
@[simp]
theorem SubgraphLeg.source_mkToType [Fintype E(G)] [Fintype L]
    (p : (L ⊕ E(G)) × (V(G) × F)) (i : Fin ((g.subgraphTaggedLegLabels attach K).count p)) :
    SubgraphLeg.source (g := g) (attach := attach) (K := K)
      ((g.subgraphTaggedLegLabels attach K).mkToType p i) = p.1 := (rfl)

open Classical in
/-- The label of a constructed occurrence is its vertex and field. -/
@[simp]
theorem SubgraphLeg.label_mkToType [Fintype E(G)] [Fintype L]
    (p : (L ⊕ E(G)) × (V(G) × F)) (i : Fin ((g.subgraphTaggedLegLabels attach K).count p)) :
    SubgraphLeg.label (g := g) (attach := attach) (K := K)
      ((g.subgraphTaggedLegLabels attach K).mkToType p i) = p.2 := (rfl)

open Classical in
/-- Transport along an equality of tagged boundaries preserves the occurrence's source. -/
@[simp]
theorem SubgraphLeg.source_cast {g g' : GraphLabeling T G L} {attach attach' : L → V(G)}
    [Fintype E(G)] [Fintype L] {K J : Graph α β}
    (h : g.subgraphTaggedLegLabels attach K = g'.subgraphTaggedLegLabels attach' J)
    (l : g.SubgraphLeg attach K) :
    SubgraphLeg.source (g := g') (attach := attach') (K := J)
      (Multiset.cast h l) = l.source := by
  simp only [SubgraphLeg.source, Multiset.cast_apply_fst]

open Classical in
/-- Transport along an equality of tagged boundaries preserves the occurrence's label. -/
@[simp]
theorem SubgraphLeg.label_cast {g g' : GraphLabeling T G L} {attach attach' : L → V(G)}
    [Fintype E(G)] [Fintype L] {K J : Graph α β}
    (h : g.subgraphTaggedLegLabels attach K = g'.subgraphTaggedLegLabels attach' J)
    (l : g.SubgraphLeg attach K) :
    SubgraphLeg.label (g := g') (attach := attach') (K := J)
      (Multiset.cast h l) = l.label := by
  simp only [SubgraphLeg.label, Multiset.cast_apply_fst]

open Classical in
/-- Transport along an equality of tagged boundaries preserves the occurrence's index. -/
@[simp]
theorem SubgraphLeg.index_cast {g g' : GraphLabeling T G L} {attach attach' : L → V(G)}
    [Fintype E(G)] [Fintype L] {K J : Graph α β}
    (h : g.subgraphTaggedLegLabels attach K = g'.subgraphTaggedLegLabels attach' J)
    (l : g.SubgraphLeg attach K) :
    SubgraphLeg.index (g := g') (attach := attach') (K := J)
      (Multiset.cast h l) = l.index := by
  simp only [SubgraphLeg.index, Multiset.cast_apply_snd, Fin.val_cast]

open Classical in
/-- Attachment of a subgraph leg to its retained vertex. -/
noncomputable def subgraphAttach [Fintype E(G)] [Fintype L] (K : Graph α β)
    (l : g.SubgraphLeg attach K) : V(K) :=
  ⟨l.label.1.val, by
    have hm := l.source_label_mem
    simp only [subgraphTaggedLegLabels, taggedLegLabelsOn_def, Multiset.mem_filter] at hm
    exact hm.2⟩

/-- The ambient vertex of a boundary attachment is the vertex recorded by the occurrence. -/
@[simp]
theorem coe_subgraphAttach [Fintype E(G)] [Fintype L] (K : Graph α β)
    (l : g.SubgraphLeg attach K) :
    (g.subgraphAttach attach K l : α) = (l.label.1 : α) := (rfl)

private theorem endFields_mem_vertexSet (hK : K ≤ G) (e : E(K)) {p : V(G) × F}
    (hp : p ∈ g.endFields (Set.inclusion hK.edgeSet_mono e)) : (p.1 : α) ∈ V(K) :=
  ((hK.inc_congr e.property).mpr (g.inc_of_mem_endFields hp)).vertex_mem

private noncomputable def restrictEndFields (hK : K ≤ G) (e : E(K)) :
    {ends : Sym2 (V(K) × F) //
      ends.map (Prod.map (Set.inclusion hK.vertexSet_mono) id) =
        g.endFields (Set.inclusion hK.edgeSet_mono e)} := by
  refine ⟨(g.endFields (Set.inclusion hK.edgeSet_mono e)).pmap
    (fun p hp => (⟨p.1.val, hp⟩, p.2)) (fun _ => g.endFields_mem_vertexSet hK e), ?_⟩
  rw [Sym2.pmap_map]
  exact (Sym2.pmap_eq_map id _ _).trans (congrFun Sym2.map_id _)

/-- The labelling of a subgraph, with the original vertex types and internal endpoint fields. -/
noncomputable def subgraph [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    GraphLabeling T K (g.SubgraphLeg attach K) where
  vertexType v := g.vertexType (Set.inclusion hK.vertexSet_mono v)
  endFields e := (g.restrictEndFields hK e).val
  endFields_map_fst e := by
    apply Sym2.map.injective (Set.inclusion_injective hK.vertexSet_mono)
    have h := congrArg (Sym2.map Prod.fst) (g.restrictEndFields hK e).property
    simp only [Sym2.map_map, Function.comp_def, Prod.map_fst, endFields_map_fst] at h ⊢
    rw [h]
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e.property
    have hEnds := (K.edgeEnds_eq_iff_isLink e ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩).mpr hxy
    rw [hEnds, Sym2.map_mk]
    exact (G.edgeEnds_eq_iff_isLink _
      (Set.inclusion hK.vertexSet_mono ⟨x, hxy.left_mem⟩)
      (Set.inclusion hK.vertexSet_mono ⟨y, hxy.right_mem⟩)).mpr (hxy.mono hK)
  legField l := l.label.2

@[simp]
theorem subgraph_vertexType [Fintype E(G)] [Fintype L] (hK : K ≤ G) (v : V(K)) :
    (g.subgraph attach hK).vertexType v = g.vertexType (Set.inclusion hK.vertexSet_mono v) := (rfl)

/-- Re-embedding a subgraph line's labelled endpoints recovers the original labelled line. -/
@[simp]
theorem map_subgraph_endFields [Fintype E(G)] [Fintype L] (hK : K ≤ G) (e : E(K)) :
    ((g.subgraph attach hK).endFields e).map
        (Prod.map (Set.inclusion hK.vertexSet_mono) id) =
      g.endFields (Set.inclusion hK.edgeSet_mono e) :=
  (g.restrictEndFields hK e).property

/-- An endpoint label on a retained line is inherited from its label in the ambient graph. -/
@[simp]
theorem mem_subgraph_endFields [Fintype E(G)] [Fintype L] (hK : K ≤ G) (e : E(K))
    {p : V(K) × F} :
    p ∈ (g.subgraph attach hK).endFields e ↔
      Prod.map (Set.inclusion hK.vertexSet_mono) id p ∈
        g.endFields (Set.inclusion hK.edgeSet_mono e) := by
  rw [← g.map_subgraph_endFields attach hK e]
  simp only [Sym2.mem_map,
    ((Set.inclusion_injective hK.vertexSet_mono).prodMap (Function.injective_id (α := F))).eq_iff,
    exists_eq_right]

/-- Re-embedding a boundary attachment gives the vertex recorded by the occurrence. -/
@[simp]
theorem inclusion_subgraphAttach [Fintype E(G)] [Fintype L] (hV : V(K) ⊆ V(G))
    (l : g.SubgraphLeg attach K) :
    Set.inclusion hV (g.subgraphAttach attach K l) = l.label.1 := (rfl)

/-- The field of a boundary leg is the field recorded by the occurrence. -/
@[simp]
theorem subgraph_legField [Fintype E(G)] [Fintype L] (hK : K ≤ G) (l : g.SubgraphLeg attach K) :
    (g.subgraph attach hK).legField l = l.label.2 := (rfl)

/-- A retained ambient leg keeps its original attachment and field. -/
theorem subgraphAttach_legField_of_source_eq_inl [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {a : L} (ha : l.source = Sum.inl a) :
    (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
      (g.subgraph attach hK).legField l) = (attach a, g.legField a) := by
  simp only [inclusion_subgraphAttach, subgraph_legField, Prod.mk.eta]
  classical
  have hm := l.source_label_mem
  rw [ha, g.inl_mem_taggedLegLabelsOn attach E(K) {v | (v : α) ∈ V(K)}] at hm
  exact hm.1

/-- A boundary leg from an internal line records an end of that omitted line. -/
theorem notMem_edgeSet_and_mem_endFields_of_source_eq_inr [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {e : E(G)} (he : l.source = Sum.inr e) :
    (e : β) ∉ E(K) ∧
      (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
        (g.subgraph attach hK).legField l) ∈ g.endFields e := by
  simp only [inclusion_subgraphAttach, subgraph_legField, Prod.mk.eta]
  classical
  have hm := l.source_label_mem
  rw [he, g.inr_mem_taggedLegLabelsOn attach E(K) {v | (v : α) ∈ V(K)}] at hm
  exact hm.1

open Classical in
/-- Enumerating boundary legs by source, ambient attachment and field recovers the tagged
boundary multiset, including all copies of repeated endpoint labels. -/
theorem map_univ_subgraphLeg_eq_subgraphTaggedLegLabels [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    (univ : Finset (g.SubgraphLeg attach K)).val.map
        (fun l => (l.source, (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
          (g.subgraph attach hK).legField l))) =
      g.subgraphTaggedLegLabels attach K := by
  refine (Multiset.map_congr rfl fun l _ => ?_).trans (Multiset.map_univ_coe _)
  rw [← l.source_label_eq_coe]
  simp only [inclusion_subgraphAttach, subgraph_legField, Prod.mk.eta]

/-- The external field multiset of the subgraph is the field projection of its boundary. -/
@[simp]
theorem externalFields_subgraph [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    (g.subgraph attach hK).externalFields = g.boundaryFields attach K := by
  rw [externalFields_def, boundaryFields_def, fieldsOn_def]
  simpa only [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map (Prod.snd ∘ Prod.snd))
      (g.map_univ_subgraphLeg_eq_subgraphTaggedLegLabels attach hK)

/-- The full graph boundary contains all ambient legs with their ambient tags. -/
@[simp]
theorem subgraphTaggedLegLabels_self [Fintype E(G)] [Fintype L] :
    g.subgraphTaggedLegLabels attach G =
      univ.val.map (fun l : L => (Sum.inl l, (attach l, g.legField l))) := by
  classical
  simp [subgraphTaggedLegLabels, taggedLegLabelsOn_def]

section RestrictionIsomorphisms

open Classical in
private noncomputable def subgraphSelfLegEquiv [Fintype E(G)] [Fintype L] :
    {e : g.SubgraphLeg attach G ≃ L // ∀ l,
      (Sum.inl (e l), (attach (e l), g.legField (e l))) = (l.source, l.label)} :=
  have h := Function.exists_equiv_of_map_univ_eq
    (u := fun l : g.SubgraphLeg attach G => (l.source, l.label))
    (v := fun l : L => (Sum.inl l, (attach l, g.legField l))) (by
      simp only [SubgraphLeg.source_label_eq_coe, Multiset.map_univ_coe,
        subgraphTaggedLegLabels_self])
  ⟨h.choose, congrFun h.choose_spec⟩

/-- Restricting to the full graph preserves the labelled graph. -/
noncomputable def subgraphSelfIso [Fintype E(G)] [Fintype L] :
    Iso (g.subgraph attach (le_refl G)) (g.subgraphAttach attach G) g attach := by
  let e := g.subgraphSelfLegEquiv attach
  refine ⟨Graph.Iso.refl G, e.val, fun _ => by simp, ?_, ?_, ?_⟩
  · intro a
    simpa [Graph.Iso.refl_edgeEquiv, Graph.Iso.refl_vertexEquiv, Sym2.equivCongr_apply,
      Set.inclusion_eq_id] using (g.map_subgraph_endFields attach (le_refl G) a).symm
  · intro l
    rw [subgraph_legField]
    exact congrArg (Prod.snd ∘ Prod.snd) (e.property l)
  · intro l
    have hl := congrArg (Prod.fst ∘ Prod.snd) (e.property l)
    simpa [Graph.Iso.refl_vertexEquiv,
      ← g.inclusion_subgraphAttach attach (le_refl G).vertexSet_mono, Set.inclusion_eq_id] using hl

/-- The graph map of full restriction is the identity. -/
@[simp]
theorem subgraphSelfIso_toIso [Fintype E(G)] [Fintype L] :
    (g.subgraphSelfIso attach).toIso = Graph.Iso.refl G := (rfl)

/-- The full restriction recovers the ambient external leg recorded by each occurrence. -/
@[simp]
theorem subgraphSelfIso_legEquiv_source [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach G) :
    Sum.inl ((g.subgraphSelfIso attach).legEquiv l) = l.source :=
  congrArg Prod.fst ((g.subgraphSelfLegEquiv attach).property l)

private def subgraphSourceInclusion [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    g.SubgraphLeg attach K ⊕ E(K) → L ⊕ E(G) :=
  Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono)

@[simp]
private theorem subgraphSourceInclusion_inl [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) :
    g.subgraphSourceInclusion attach hK (Sum.inl l) = l.source := (rfl)

@[simp]
private theorem subgraphSourceInclusion_inr [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (e : E(K)) :
    g.subgraphSourceInclusion attach hK (Sum.inr e) =
      Sum.inr (Set.inclusion hK.edgeSet_mono e) := (rfl)

open Classical in
private theorem map_subgraph_omittedEndLabels [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) :
    ((univ.filter fun e : E(K) => (e : β) ∉ E(J)).val.bind fun e =>
      ((g.subgraph attach hK).endFields e).toMultiset.map fun x => (Sum.inr e, x)).map
      (Prod.map (g.subgraphSourceInclusion attach hK)
        (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
      (univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val.bind
        (fun e => (g.endFields e).toMultiset.map fun x => (Sum.inr e, x)) := by
  rw [← Finset.filter_filter, ← EpsilonEridani.Finset.map_univ_embeddingOfSubset hK.edgeSet_mono,
    Finset.filter_map, Finset.map_val]
  exact EpsilonEridani.Multiset.map_prodMap_bind_map (Set.embeddingOfSubset _ _ hK.edgeSet_mono)
    (fun e => ((g.subgraph attach hK).endFields e).toMultiset)
    (fun e => (g.endFields e).toMultiset) Sum.inr Sum.inr
    (g.subgraphSourceInclusion attach hK) _ (fun e _ => by
      rw [EpsilonEridani.Set.embeddingOfSubset_apply, subgraphSourceInclusion_inr]) (fun e _ => by
      rw [← Sym2.toMultiset_map, g.map_subgraph_endFields attach hK e,
        EpsilonEridani.Set.embeddingOfSubset_apply])

open Classical in
/-- Nested restriction recovers the direct tagged boundary by including new internal ends and
recovering the ambient source of each intermediate leg. -/
@[simp↓]
theorem map_subgraphTaggedLegLabels_subgraph [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    ((g.subgraph attach hK).subgraphTaggedLegLabels (g.subgraphAttach attach K) J).map
        (Prod.map (Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono))
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
      g.subgraphTaggedLegLabels attach J := by
  let tag (e : E(G)) : Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
    (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)
  let legs : Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
    (univ : Finset L).val.map fun l => (Sum.inl l, (attach l, g.legField l))
  let p := fun x : (L ⊕ E(G)) × (V(G) × F) => (x.2.1 : α) ∈ V(J)
  -- Intermediate external legs recover their ambient tags and labels.
  have hLegs :
      (univ.val.map fun l : g.SubgraphLeg attach K =>
        (Sum.inl l, (g.subgraphAttach attach K l, (g.subgraph attach hK).legField l))).map
        (Prod.map (g.subgraphSourceInclusion attach hK)
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
        g.subgraphTaggedLegLabels attach K := by
    simpa only [Multiset.map_map, Function.comp_def, Prod.map_apply', subgraphSourceInclusion_inl,
      id_eq] using g.map_univ_subgraphLeg_eq_subgraphTaggedLegLabels attach hK
  -- Transport both contributions, then combine the lines omitted at either step.
  have hSource : Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono) =
      g.subgraphSourceInclusion attach hK := rfl
  conv_lhs => rw [subgraphTaggedLegLabels, taggedLegLabelsOn_def]
  rw [hSource]
  rw [Multiset.filter_congr (q := p ∘ Prod.map (g.subgraphSourceInclusion attach hK)
    (Prod.map (Set.inclusion hK.vertexSet_mono) id)) (fun _ _ => by
      simp only [p, Set.mem_ofPred_eq, Function.comp_apply, Prod.map_fst, Prod.map_snd,
        Set.coe_inclusion]), ← Multiset.filter_map]
  rw [Multiset.map_add, g.map_subgraph_omittedEndLabels attach (J := J) hK, hLegs]
  calc
    _ = ((univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val.bind tag +
          ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind tag + legs)).filter p := by
      have hVertices : {v : V(G) | (v : α) ∈ V(J)} ⊆ {v | (v : α) ∈ V(K)} :=
        fun _ hv => hJ.vertexSet_mono hv
      have hFilter := g.filter_taggedLegLabelsOn_of_subset attach E(K) hVertices
      simp only [Set.mem_ofPred_eq] at hFilter
      rw [Multiset.filter_add, subgraphTaggedLegLabels, hFilter, taggedLegLabelsOn_def]
      simp only [p, tag, legs, Set.mem_ofPred_eq, Multiset.filter_add]
    _ = (((univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val +
          (univ.filter fun e : E(G) => (e : β) ∉ E(K)).val).bind tag + legs).filter p := by
      rw [Multiset.add_bind, add_assoc]
    _ = g.subgraphTaggedLegLabels attach J := by
      simp only [subgraphTaggedLegLabels, taggedLegLabelsOn_def, Finset.filter_val]
      rw [EpsilonEridani.Multiset.filter_and_add_filter_not
        (fun e : E(G) => (e : β) ∈ E(K)) (fun e => (e : β) ∉ E(J))
        (fun _ _ hn he => hn (hJ.edgeSet_mono he))]
      simp only [tag, legs, p, Set.mem_ofPred_eq]

/-- Computing the boundary fields of a nested subgraph agrees with direct restriction. -/
@[simp]
theorem boundaryFields_subgraph [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    (g.subgraph attach hK).boundaryFields (g.subgraphAttach attach K) J =
      g.boundaryFields attach J := by
  simpa only [boundaryFields_def, fieldsOn_def, Multiset.map_map, Function.comp_def,
    Prod.map_apply', id_eq] using
    congrArg (Multiset.map (Prod.snd ∘ Prod.snd))
      (g.map_subgraphTaggedLegLabels_subgraph attach hK hJ)

open Classical in
private theorem SubgraphLeg.index_lt_count_of_vertex_mem [Fintype E(G)] [Fintype L]
    {J : Graph α β} (hJ : J ≤ K) (l : g.SubgraphLeg attach K)
    (hv : (l.label.1 : α) ∈ V(J)) :
    l.index < (g.subgraphTaggedLegLabels attach J).count (l.source, l.label) := by
  have hVertices : {v : V(G) | (v : α) ∈ V(J)} ⊆ {v : V(G) | (v : α) ∈ V(K)} :=
    fun _ hv => hJ.vertexSet_mono hv
  calc
    l.index <
        (g.taggedLegLabelsOn attach E(K) {v | (v : α) ∈ V(J)}).count (l.source, l.label) := by
      rw [← g.filter_taggedLegLabelsOn_of_subset attach E(K) hVertices,
        Multiset.count_filter_of_pos (a := (l.source, l.label)) hv]
      exact l.index_lt_count
    _ ≤ _ := Multiset.count_le_of_le _
      (g.taggedLegLabelsOn_le_of_subset attach _ hJ.edgeSet_mono)

open Classical in
private theorem SubgraphLeg.source_ne_retained_edge [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) (hK : K ≤ G) (e : E(K)) :
    l.source ≠ Sum.inr (Set.inclusion hK.edgeSet_mono e) := by
  intro he
  exact (g.notMem_edgeSet_and_mem_endFields_of_source_eq_inr attach hK l he).1 e.property

private theorem inclusion_nestedLegLabel_of_source_eq_inl [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J)
    {x : g.SubgraphLeg attach K} (hx : l.source = Sum.inl x) :
    Prod.map (Set.inclusion hK.vertexSet_mono) id l.label = x.label := by
  let k := g.subgraph attach hK
  let a := g.subgraphAttach attach K
  have hl : l.label = (a x, k.legField x) := by
    simpa only [inclusion_subgraphAttach, subgraph_legField, Prod.mk.eta] using
      k.subgraphAttach_legField_of_source_eq_inl a hJ l hx
  simpa only [Prod.map_apply', id_eq, inclusion_subgraphAttach, subgraph_legField, Prod.mk.eta,
    k, a] using congrArg (Prod.map (Set.inclusion hK.vertexSet_mono) id) hl

open Classical in
private noncomputable def subgraphSubgraphLegMap [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    g.SubgraphLeg attach J := by
  let k := g.subgraph attach hK
  let a := g.subgraphAttach attach K
  let label := Prod.map (Set.inclusion hK.vertexSet_mono) (@id F)
  refine (g.subgraphTaggedLegLabels attach J).mkToType
    (g.subgraphSourceInclusion attach hK l.source, label l.label)
    ⟨Sum.elim SubgraphLeg.index (fun _ => l.index) l.source, ?_⟩
  have hv : ((label l.label).1 : α) ∈ V(J) := by
    simp only [label, Prod.map_fst, Set.coe_inclusion]
    rw [← k.inclusion_subgraphAttach a hJ.vertexSet_mono l]
    exact (k.subgraphAttach a J l).property
  cases hs : l.source with
  | inl x =>
    have hl : label l.label = x.label :=
      g.inclusion_nestedLegLabel_of_source_eq_inl attach hK hJ l hs
    simp only [subgraphSourceInclusion_inl, Sum.elim_inl, hl]
    exact x.index_lt_count_of_vertex_mem g attach hJ (hl ▸ hv)
  | inr e =>
    have he := k.notMem_edgeSet_and_mem_endFields_of_source_eq_inr a hJ l hs
    have hvK : (l.label.1 : α) ∈ V(J) := by
      simpa only [label, Prod.map_fst, Set.coe_inclusion] using hv
    have heG : ((Set.inclusion hK.edgeSet_mono e : E(G)) : β) ∉ E(J) := by
      simpa only [Set.coe_inclusion] using he.1
    have hi := l.index_lt_count
    rw [hs, k.count_inr_taggedLegLabelsOn a E(J) {v | (v : α) ∈ V(J)} e l.label he.1 hvK] at hi
    simp only [subgraphSourceInclusion_inr, Sum.elim_inr,
      g.count_inr_taggedLegLabelsOn attach E(J) {v | (v : α) ∈ V(J)}
        (Set.inclusion hK.edgeSet_mono e) _ heG hv,
      ← g.map_subgraph_endFields attach hK e, Sym2.toMultiset_map]
    rw [Multiset.count_map_eq_count' _ _
      ((Set.inclusion_injective hK.vertexSet_mono).prodMap Function.injective_id)]
    exact hi

open Classical in
private theorem subgraphSubgraphLegMap_source [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    (g.subgraphSubgraphLegMap attach hK hJ l).source =
      g.subgraphSourceInclusion attach hK l.source := by
  simp only [subgraphSubgraphLegMap, SubgraphLeg.source_mkToType]

open Classical in
private theorem subgraphSubgraphLegMap_label [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    (g.subgraphSubgraphLegMap attach hK hJ l).label =
      Prod.map (Set.inclusion hK.vertexSet_mono) id l.label := by
  simp only [subgraphSubgraphLegMap, SubgraphLeg.label_mkToType]

open Classical in
private theorem subgraphSubgraphLegMap_index [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    (g.subgraphSubgraphLegMap attach hK hJ l).index =
      Sum.elim SubgraphLeg.index (fun _ => l.index) l.source := by
  simp only [subgraphSubgraphLegMap, SubgraphLeg.index_mkToType]

open Classical in
private theorem subgraphSubgraphLegMap_injective [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    Function.Injective (g.subgraphSubgraphLegMap attach hK hJ) := by
  let k := g.subgraph attach hK
  let a := g.subgraphAttach attach K
  let label := Prod.map (Set.inclusion hK.vertexSet_mono) (@id F)
  have hlab : Function.Injective label :=
    (Set.inclusion_injective hK.vertexSet_mono).prodMap Function.injective_id
  intro l r hlr
  have hs := congrArg SubgraphLeg.source hlr
  have hp := congrArg SubgraphLeg.label hlr
  have hi := congrArg SubgraphLeg.index hlr
  simp only [subgraphSubgraphLegMap_source] at hs
  simp only [subgraphSubgraphLegMap_label] at hp
  simp only [subgraphSubgraphLegMap_index] at hi
  have hSame : l.source = r.source := by
    cases hls : l.source <;> cases hrs : r.source <;>
      simp only [hls, hrs, subgraphSourceInclusion_inl, subgraphSourceInclusion_inr] at hs
    case inl.inl x y =>
      have hx := g.inclusion_nestedLegLabel_of_source_eq_inl attach hK hJ l hls
      have hy := g.inclusion_nestedLegLabel_of_source_eq_inl attach hK hJ r hrs
      have hxy : x.label = y.label := hx.symm.trans (hp.trans hy)
      exact congrArg Sum.inl
        (SubgraphLeg.ext hs hxy (by simpa only [hls, hrs, Sum.elim_inl] using hi))
    case inl.inr x e => exact (x.source_ne_retained_edge g attach hK e hs).elim
    case inr.inl e y => exact (y.source_ne_retained_edge g attach hK e hs.symm).elim
    case inr.inr =>
      exact congrArg Sum.inr (Set.inclusion_injective hK.edgeSet_mono (Sum.inr.inj hs))
  refine SubgraphLeg.ext hSame (hlab hp) ?_
  cases hls : l.source with
  | inl x =>
    rw [l.index_eq_zero_of_source_eq_inl hls,
      r.index_eq_zero_of_source_eq_inl (hSame.symm.trans hls)]
  | inr e =>
    simpa only [hls, hSame.symm.trans hls, Sum.elim_inr] using hi

open Classical in
private noncomputable def subgraphSubgraphLegEquiv [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    {e : ((g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) ≃
        g.SubgraphLeg attach J // ∀ l,
      ((e l).source, (e l).label) =
        (g.subgraphSourceInclusion attach hK l.source,
          Prod.map (Set.inclusion hK.vertexSet_mono) id l.label) ∧
        (e l).index = Sum.elim SubgraphLeg.index (fun _ => l.index) l.source} := by
  have hcard : Fintype.card ((g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) =
      Fintype.card (g.SubgraphLeg attach J) := by
    rw [Multiset.card_coe, Multiset.card_coe, ← g.map_subgraphTaggedLegLabels_subgraph attach hK hJ,
      Multiset.card_map]
  refine ⟨Equiv.ofBijective (g.subgraphSubgraphLegMap attach hK hJ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨g.subgraphSubgraphLegMap_injective attach hK hJ, hcard⟩), ?_⟩
  intro l
  simp only [Equiv.ofBijective_apply, subgraphSubgraphLegMap_source,
    subgraphSubgraphLegMap_label, subgraphSubgraphLegMap_index, and_self]

/-- Restricting first to an intermediate subgraph and then to a smaller one gives the same
labelled graph up to isomorphism as restricting directly to the smaller subgraph. -/
noncomputable def subgraphSubgraphIso [Fintype E(G)] [Fintype L] [Fintype E(K)] {J : Graph α β}
    (hK : K ≤ G) (hJ : J ≤ K) :
    Iso ((g.subgraph attach hK).subgraph (g.subgraphAttach attach K) hJ)
      ((g.subgraph attach hK).subgraphAttach (g.subgraphAttach attach K) J)
      (g.subgraph attach (hJ.trans hK)) (g.subgraphAttach attach J) := by
  let e := g.subgraphSubgraphLegEquiv attach hK hJ
  refine ⟨Graph.Iso.refl J, e.val, fun _ => by simp, ?_, ?_, ?_⟩
  · intro edge
    simp only [Graph.Iso.refl_edgeEquiv, Graph.Iso.refl_vertexEquiv, Equiv.refl_apply,
      Equiv.prodCongr_refl_refl, Sym2.equivCongr_apply, Equiv.coe_refl]
    rw [congrFun Sym2.map_id, id_eq]
    apply Sym2.map.injective
      ((Set.inclusion_injective (hJ.trans hK).vertexSet_mono).prodMap Function.injective_id)
    have hMap : Prod.map (Set.inclusion (hJ.trans hK).vertexSet_mono) (@id F) =
        Prod.map (Set.inclusion hK.vertexSet_mono) id ∘
          Prod.map (Set.inclusion hJ.vertexSet_mono) id := by
      rw [Prod.map_comp_map, Set.inclusion_comp_inclusion, Function.id_comp]
    calc
      _ = g.endFields (Set.inclusion (hJ.trans hK).edgeSet_mono edge) :=
        g.map_subgraph_endFields attach (hJ.trans hK) edge
      _ = _ := by
        rw [hMap, ← Sym2.map_map,
          (g.subgraph attach hK).map_subgraph_endFields (g.subgraphAttach attach K) hJ,
          g.map_subgraph_endFields attach hK,
          Set.inclusion_inclusion hJ.edgeSet_mono hK.edgeSet_mono]
  · intro l
    rw [subgraph_legField, subgraph_legField]
    exact congrArg (Prod.snd ∘ Prod.snd) (e.property l).1
  · intro l
    rw [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
    apply Set.inclusion_injective (hJ.trans hK).vertexSet_mono
    rw [g.inclusion_subgraphAttach attach (hJ.trans hK).vertexSet_mono,
      ← Set.inclusion_comp_inclusion hJ.vertexSet_mono hK.vertexSet_mono,
      Function.comp_apply,
      (g.subgraph attach hK).inclusion_subgraphAttach (g.subgraphAttach attach K) hJ.vertexSet_mono]
    exact congrArg (Prod.fst ∘ Prod.snd) (e.property l).1

/-- The graph map of nested restriction is the identity. -/
@[simp]
theorem subgraphSubgraphIso_toIso [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    (g.subgraphSubgraphIso attach hK hJ).toIso = Graph.Iso.refl J := (rfl)

/-- The nested restriction isomorphism recovers the source of an intermediate leg, or
embeds its intermediate internal line into the ambient graph. -/
@[simp]
theorem subgraphSubgraphIso_legEquiv_source [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    ((g.subgraphSubgraphIso attach hK hJ).legEquiv l).source =
      Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono) l.source :=
  congrArg Prod.fst ((g.subgraphSubgraphLegEquiv attach hK hJ).property l).1

/-- Nested restriction includes the boundary vertex and preserves the field. -/
@[simp]
theorem subgraphSubgraphIso_legEquiv_label [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    ((g.subgraphSubgraphIso attach hK hJ).legEquiv l).label =
      (Set.inclusion hK.vertexSet_mono l.label.1, l.label.2) :=
  congrArg Prod.snd ((g.subgraphSubgraphLegEquiv attach hK hJ).property l).1

/-- Nested restriction recovers the intermediate leg index or preserves the new endpoint index. -/
@[simp]
theorem subgraphSubgraphIso_legEquiv_index [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    ((g.subgraphSubgraphIso attach hK hJ).legEquiv l).index =
      Sum.elim SubgraphLeg.index (fun _ => l.index) l.source :=
  ((g.subgraphSubgraphLegEquiv attach hK hJ).property l).2

variable {α' β' L' : Type*} {H : Graph α' β'} {g attach}
  {h : GraphLabeling T H L'} {attach' : L' → V(H)}

-- Rewrite the map before simp expands its tagged-label equivalence.
/-- Relabelling transports the tagged boundary multiset to that of the mapped subgraph. -/
@[simp↓]
theorem Iso.map_subgraphTaggedLegLabels [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    (g.subgraphTaggedLegLabels attach S.val).map f.taggedLegLabelEquiv =
      h.subgraphTaggedLegLabels attach' (f.toIso.mapSubgraph S) :=
  f.map_taggedLegLabelsOn
    (fun e => by simp only [Graph.Iso.edgeSet_mapSubgraph, Graph.Iso.mem_mapEdgeSet_iff,
      Equiv.symm_apply_apply])
    (fun v => by simp only [Set.mem_ofPred_eq, Graph.Iso.vertexSet_mapSubgraph,
      Graph.Iso.mem_mapVertexSet_iff, Equiv.symm_apply_apply])

/-- Relabelling preserves the boundary field multiset, including its multiplicities. -/
@[simp]
theorem Iso.boundaryFields_mapSubgraph [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    h.boundaryFields attach' (f.toIso.mapSubgraph S) = g.boundaryFields attach S.val := by
  simpa only [boundaryFields_def, fieldsOn_def, Multiset.map_map, Function.comp_def,
    Iso.taggedLegLabelEquiv_apply] using
    congrArg (Multiset.map (Prod.snd ∘ Prod.snd)) (f.map_subgraphTaggedLegLabels S).symm

open Classical in
private noncomputable def Iso.subgraphLegEquiv [Fintype E(G)] [Fintype E(H)] [Fintype L]
    [Fintype L'] (f : Iso g attach h attach') (S : Set.Iic G) :
    {e : g.SubgraphLeg attach S.val ≃ h.SubgraphLeg attach' (f.toIso.mapSubgraph S) // ∀ l,
      ((e l).source, (e l).label) =
        (Sum.map f.legEquiv f.edgeEquiv l.source,
          (f.vertexEquiv.prodCongr (Equiv.refl F)) l.label) ∧ (e l).index = l.index} := by
  -- A multiset occurrence is a tagged label paired with a bounded index. The sigma
  -- equivalence relabels the occurrence and casts its index along the count equality.
  let legs := g.subgraphTaggedLegLabels attach S.val
  let legs' := h.subgraphTaggedLegLabels attach' (f.toIso.mapSubgraph S)
  have hCount (p) : legs.count p = legs'.count (f.taggedLegLabelEquiv p) := by
    dsimp only [legs, legs']
    rw [← f.map_subgraphTaggedLegLabels S,
      Multiset.count_map_eq_count' _ _ f.taggedLegLabelEquiv.injective]
  let indexEquiv (p) := finCongr (hCount p)
  let e : g.SubgraphLeg attach S.val ≃ h.SubgraphLeg attach' (f.toIso.mapSubgraph S) :=
    Equiv.sigmaCongr (β₂ := fun p => Fin (legs'.count p)) f.taggedLegLabelEquiv indexEquiv
  have he (l : g.SubgraphLeg attach S.val) :
      e l = ⟨f.taggedLegLabelEquiv l.1, indexEquiv l.1 l.2⟩ := rfl
  refine ⟨e, fun l => ⟨?_, ?_⟩⟩
  · rw [SubgraphLeg.source_label_eq_coe]
    exact (congrArg Sigma.fst (he l)).trans (f.taggedLegLabelEquiv_apply l.1)
  · rw [he l]
    simpa only [SubgraphLeg.index] using finCongr_apply_coe (hCount l.1) l.2

/-- Restriction to a subgraph is preserved by relabelling the ambient graph. -/
noncomputable def Iso.subgraph [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    Iso (g.subgraph attach S.property) (g.subgraphAttach attach S.val)
      (h.subgraph attach' (f.toIso.mapSubgraph_le S))
      (h.subgraphAttach attach' (f.toIso.mapSubgraph S)) := by
  let e := f.subgraphLegEquiv S
  have hv (v : V(S.val)) :
      Set.inclusion (f.toIso.mapSubgraph_le S).vertexSet_mono
        ((f.toIso.subgraphIso S).vertexEquiv v) =
        f.vertexEquiv (Set.inclusion S.property.vertexSet_mono v) := by
    apply Subtype.ext
    exact f.toIso.coe_subgraphIso_vertexEquiv_apply S v
  have he (edge : E(S.val)) :
      Set.inclusion (f.toIso.mapSubgraph_le S).edgeSet_mono
        ((f.toIso.subgraphIso S).edgeEquiv edge) =
        f.edgeEquiv (Set.inclusion S.property.edgeSet_mono edge) := by
    apply Subtype.ext
    exact f.toIso.coe_subgraphIso_edgeEquiv_apply S edge
  refine ⟨f.toIso.subgraphIso S, e.val, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [subgraph_vertexType, hv, f.vertexType_eq, subgraph_vertexType]
  · intro edge
    apply Sym2.map.injective
      ((Set.inclusion_injective (f.toIso.mapSubgraph_le S).vertexSet_mono).prodMap
        Function.injective_id)
    rw [map_subgraph_endFields, he, Sym2.equivCongr_apply, Sym2.map_map]
    have hMap : Prod.map (Set.inclusion (f.toIso.mapSubgraph_le S).vertexSet_mono) (@id F) ∘
        ((f.toIso.subgraphIso S).vertexEquiv.prodCongr (Equiv.refl F)) =
        (f.vertexEquiv.prodCongr (Equiv.refl F)) ∘ Prod.map
          (Set.inclusion S.property.vertexSet_mono) id := by
      simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_comp_map, Function.id_comp]
      exact congrArg (fun m => Prod.map m (@id F)) (funext hv)
    rw [hMap, ← Sym2.map_map, map_subgraph_endFields]
    simpa only [Sym2.equivCongr_apply] using f.endFields_eq
      (Set.inclusion S.property.edgeSet_mono edge)
  · intro l
    rw [subgraph_legField, subgraph_legField]
    exact congrArg (Prod.snd ∘ Prod.snd) (e.property l).1
  · intro l
    apply Set.inclusion_injective (f.toIso.mapSubgraph_le S).vertexSet_mono
    rw [hv]
    rw [g.inclusion_subgraphAttach attach S.property.vertexSet_mono,
      h.inclusion_subgraphAttach attach' (f.toIso.mapSubgraph_le S).vertexSet_mono]
    exact congrArg (Prod.fst ∘ Prod.snd) (e.property l).1

/-- Relabelling transports a boundary occurrence by the ambient leg or edge equivalence. -/
@[simp]
theorem Iso.subgraph_legEquiv_source [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) (l : g.SubgraphLeg attach S.val) :
    ((f.subgraph S).legEquiv l).source = Sum.map f.legEquiv f.edgeEquiv l.source :=
  congrArg Prod.fst ((f.subgraphLegEquiv S).property l).1

/-- Relabelling transports the vertex and preserves the field of a boundary occurrence. -/
@[simp]
theorem Iso.subgraph_legEquiv_label [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) (l : g.SubgraphLeg attach S.val) :
    ((f.subgraph S).legEquiv l).label = (f.vertexEquiv l.label.1, l.label.2) :=
  congrArg Prod.snd ((f.subgraphLegEquiv S).property l).1

/-- Relabelling preserves the index among copies of a tagged label. -/
@[simp]
theorem Iso.subgraph_legEquiv_index [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) (l : g.SubgraphLeg attach S.val) :
    ((f.subgraph S).legEquiv l).index = l.index :=
  ((f.subgraphLegEquiv S).property l).2

/-- The graph map is the restriction of the ambient graph isomorphism. -/
@[simp]
theorem Iso.subgraph_toIso [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    (f.subgraph S).toIso = f.toIso.subgraphIso S := (rfl)

open Classical in
/-- Identity relabelling fixes each boundary occurrence. -/
@[simp]
theorem Iso.refl_subgraph_legEquiv [Fintype E(G)] [Fintype L] (S : Set.Iic G)
    (l : g.SubgraphLeg attach S.val) :
    let hS : (Iso.refl g attach).toIso.mapSubgraph S = S.val := by
      rw [Iso.refl_toIso, Graph.Iso.mapSubgraph_refl]
    Multiset.cast (congrArg (g.subgraphTaggedLegLabels attach) hS)
      (((Iso.refl g attach).subgraph S).legEquiv l) = l := by
  intro hS
  apply SubgraphLeg.ext
  · rw [SubgraphLeg.source_cast]
    simp [Graph.Iso.refl_edgeEquiv]
  · rw [SubgraphLeg.label_cast]
    simp [Graph.Iso.refl_vertexEquiv]
  · rw [SubgraphLeg.index_cast]
    simp only [Iso.subgraph_legEquiv_index]

open Classical in
/-- Composite relabelling agrees with successive relabelling on each boundary occurrence. -/
@[simp]
theorem Iso.trans_subgraph_legEquiv [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    {α'' β'' L'' : Type*} {M : Graph α'' β''} {k : GraphLabeling T M L''}
    {attach'' : L'' → V(M)} [Fintype E(M)] [Fintype L'']
    (f : Iso g attach h attach') (f' : Iso h attach' k attach'')
    (S : Set.Iic G) (l : g.SubgraphLeg attach S.val) :
    let S' : Set.Iic H := ⟨f.toIso.mapSubgraph S, f.toIso.mapSubgraph_le S⟩
    let hS : (f.trans f').toIso.mapSubgraph S = f'.toIso.mapSubgraph S' := by
      rw [Iso.trans_toIso, Graph.Iso.mapSubgraph_trans]
      exact congrArg f'.toIso.mapSubgraph (Graph.Iso.mk_mapSubgraph f.toIso S).symm
    Multiset.cast (congrArg (k.subgraphTaggedLegLabels attach'') hS)
      (((f.trans f').subgraph S).legEquiv l) =
      (f'.subgraph S').legEquiv ((f.subgraph S).legEquiv l) := by
  intro S' hS
  apply SubgraphLeg.ext
  · rw [SubgraphLeg.source_cast]
    simp only [Iso.subgraph_legEquiv_source, Iso.trans_legEquiv, Iso.trans_toIso,
      Graph.Iso.trans_edgeEquiv]
    cases l.source <;> rfl
  · rw [SubgraphLeg.label_cast]
    simp [Graph.Iso.trans_vertexEquiv]
  · rw [SubgraphLeg.index_cast]
    simp only [Iso.subgraph_legEquiv_index]

end RestrictionIsomorphisms

section IncidentFields

variable [Fintype E(G)] [Fintype L]
variable [DecidableEq V(G)] [DecidableEq V(K)]

/-- At each retained vertex the subgraph sees exactly the original incident fields.
The ends of omitted lines enter its external-leg contribution. -/
@[simp]
theorem incidentFields_subgraph [Fintype E(K)] (hK : K ≤ G) (v : V(K)) :
    (g.subgraph attach hK).incidentFields (g.subgraphAttach attach K) v =
      g.incidentFields attach (Set.inclusion hK.vertexSet_mono v) := by
  have hJ : Graph.noEdge {(v : α)} β ≤ K :=
    Graph.noEdge_le_iff.mpr (Set.singleton_subset_iff.mpr v.property)
  have hSingleton {S : Set α} (u : S) :
      {x : S | (x : α) ∈ ({(u : α)} : Set α)} = {u} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
  rw [← fieldsOn_empty_singleton, ← fieldsOn_empty_singleton]
  simpa only [boundaryFields_def, Graph.edgeSet_noEdge, Graph.vertexSet_noEdge,
    hSingleton v, hSingleton (Set.inclusion hK.vertexSet_mono v)] using
    g.boundaryFields_subgraph attach hK hJ

variable {g attach}

/-- Subgraph vertex compatibility is exactly ambient compatibility at retained vertices. -/
theorem isVertexCompatible_subgraph_iff [Fintype E(K)] (hK : K ≤ G) :
    (g.subgraph attach hK).IsVertexCompatible (g.subgraphAttach attach K) ↔
      ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
        (g.vertexType u).val.fields = g.incidentFields attach u := by
  simp only [isVertexCompatible_iff, subgraph_vertexType, incidentFields_subgraph]

/-- A compatible vertex labelling restricts to a compatible labelling of any subgraph. -/
theorem IsVertexCompatible.subgraph [Fintype E(K)] (h : g.IsVertexCompatible attach) (hK : K ≤ G) :
    (g.subgraph attach hK).IsVertexCompatible (g.subgraphAttach attach K) :=
  (isVertexCompatible_subgraph_iff hK).mpr fun v =>
    (isVertexCompatible_iff ..).mp h (Set.inclusion hK.vertexSet_mono v)

end IncidentFields

variable {g attach}

/-- Subgraph propagator powers agree with the ambient power equations on retained lines. -/
theorem hasPropagatorPowers_subgraph_iff [Fintype E(G)] [Fintype L]
    (hK : K ≤ G) (d : ℕ) (ν : β → ℝ) :
    (g.subgraph attach hK).HasPropagatorPowers d ν ↔ ∀ e : E(K),
      let u := Set.inclusion hK.edgeSet_mono e
      2 * ν u = d - ((g.endFields u).toMultiset.map fun p => (T.fieldDim d p.2 : ℝ)).sum := by
  rw [hasPropagatorPowers_iff]
  apply forall_congr'
  intro e
  simp only [← g.map_subgraph_endFields attach hK e, Sym2.toMultiset_map, Multiset.map_map,
    Function.comp_def, Prod.map_snd, id_eq]

/-- Retained lines have the same effective propagator powers in the subgraph. -/
theorem HasPropagatorPowers.subgraph [Fintype E(G)] [Fintype L] {d : ℕ} {ν : β → ℝ}
    (h : g.HasPropagatorPowers d ν) (hK : K ≤ G) :
    (g.subgraph attach hK).HasPropagatorPowers d ν :=
  (hasPropagatorPowers_subgraph_iff hK d ν).mpr fun e =>
    (g.hasPropagatorPowers_iff d ν).mp h (Set.inclusion hK.edgeSet_mono e)

/-- The superficial degree of a candidate graph uses the finsum of the derivative counts at
retained ambient vertices. The power-counting interpretation is for finite vertex and edge sets.
The derivative finsum is zero if infinitely many retained vertices have nonzero derivative count.
For fixed dimension and powers this gives the degree function used by renormalization parts
and forests. -/
noncomputable def superficialDegreeOn (g : GraphLabeling T G L) (d : ℝ) (ν : β → ℝ)
    (K : Graph α β) : ℝ :=
  FeynmanIntegrals.superficialDegree d K ν
    (∑ᶠ v ∈ {v : V(G) | (v : α) ∈ V(K)}, (g.vertexType v).val.derivatives)

/-- The numerator degree is the finsum of derivative counts at the retained ambient vertices. -/
theorem superficialDegreeOn_def (g : GraphLabeling T G L) (d : ℝ) (ν : β → ℝ) (K : Graph α β) :
    g.superficialDegreeOn d ν K = FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v ∈ {v : V(G) | (v : α) ∈ V(K)}, (g.vertexType v).val.derivatives) := (rfl)

/-- When all vertices of `K` lie in `G`, the derivative finsum can be indexed by `V(K)`. -/
theorem superficialDegreeOn_eq_finsum (hV : V(K) ⊆ V(G)) (d : ℝ) (ν : β → ℝ) :
    g.superficialDegreeOn d ν K = FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v : V(K), (g.vertexType (Set.inclusion hV v)).val.derivatives) := by
  rw [superficialDegreeOn_def, ← Set.range_inclusion hV,
    finsum_mem_range (Set.inclusion_injective hV)]

/-- On a subgraph the ambient-labelled degree equals the degree computed from inherited labels. -/
theorem superficialDegreeOn_eq_of_le [Fintype E(G)] [Fintype L] (attach : L → V(G)) (hK : K ≤ G)
    (d : ℝ) (ν : β → ℝ) :
    g.superficialDegreeOn d ν K = FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v, ((g.subgraph attach hK).vertexType v).val.derivatives) := by
  simp only [superficialDegreeOn_eq_finsum hK.vertexSet_mono, subgraph_vertexType]

/-- The degree of a nested subgraph is the same when computed from the intermediate labels. -/
@[simp]
theorem superficialDegreeOn_subgraph [Fintype E(G)] [Fintype L] (attach : L → V(G))
    (hK : K ≤ G) {J : Graph α β} (hJ : J ≤ K) (d : ℝ) (ν : β → ℝ) :
    (g.subgraph attach hK).superficialDegreeOn d ν J = g.superficialDegreeOn d ν J := by
  rw [superficialDegreeOn_eq_finsum hJ.vertexSet_mono,
    superficialDegreeOn_eq_finsum (hJ.trans hK).vertexSet_mono]
  simp only [subgraph_vertexType, Set.inclusion_inclusion]

/-- Relabelling preserves the degree on a subgraph when powers agree on its corresponding lines. -/
theorem Iso.superficialDegreeOn_mapSubgraph {α' β' L' : Type*} {H : Graph α' β'}
    {h : GraphLabeling T H L'} {attach' : L' → V(H)} (f : Iso g attach h attach')
    (S : Set.Iic G) (d : ℝ) {ν : β → ℝ} {ν' : β' → ℝ}
    (hν : ∀ e : E(S.val), ν e = ν' (f.edgeEquiv (Set.inclusion S.property.edgeSet_mono e))) :
    h.superficialDegreeOn d ν' (f.toIso.mapSubgraph S) = g.superficialDegreeOn d ν S.val := by
  let e := f.toIso.subgraphIso S
  have hS := f.toIso.mapSubgraph_le S
  rw [superficialDegreeOn_eq_finsum hS.vertexSet_mono,
    superficialDegreeOn_eq_finsum S.property.vertexSet_mono]
  have hDerivatives :
      (∑ᶠ v : V(S.val),
        (g.vertexType (Set.inclusion S.property.vertexSet_mono v)).val.derivatives) =
      ∑ᶠ v : V(f.toIso.mapSubgraph S),
        (h.vertexType (Set.inclusion hS.vertexSet_mono v)).val.derivatives :=
    finsum_eq_of_bijective e.vertexEquiv e.vertexEquiv.bijective fun v => by
      have hv : f.vertexEquiv (Set.inclusion S.property.vertexSet_mono v) =
          Set.inclusion hS.vertexSet_mono (e.vertexEquiv v) :=
        Subtype.ext (f.toIso.coe_subgraphIso_vertexEquiv_apply S v).symm
      rw [← hv, f.vertexType_eq]
  rw [← hDerivatives]
  exact e.superficialDegree_eq fun a => by
    simpa only [e, Graph.Iso.coe_subgraphIso_edgeEquiv_apply] using hν a

/-- A connected, superficially divergent subgraph has external fields allowed by power counting
when the ambient labelling is compatible at its retained vertices and the powers in the degree
satisfy the propagator-power relation on its retained lines. A compatible labelling of the
contraction in the same theory also requires a vertex type in `T.vertices` with these fields. -/
theorem externalFields_subgraph_mem_renormalizationStructures
    [Fintype E(G)] [Fintype L] [DecidableEq V(G)] (hK : K ≤ G)
    (h : ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
      (g.vertexType u).val.fields = g.incidentFields attach u)
    (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : (g.subgraph attach hK).HasPropagatorPowers d ν)
    (hω : 0 ≤ g.superficialDegreeOn d ν K) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
  have := hc.finite_connectedComponent
  have := EpsilonEridani.Graph.finite_vertexSet (K := K)
  let _ := Fintype.ofFinite V(K)
  rw [superficialDegreeOn_eq_of_le attach hK] at hω
  exact ((isVertexCompatible_subgraph_iff hK).mpr h).externalFields_mem_renormalizationStructures
    hc d ν hν (by simpa only [finsum_eq_sum_of_fintype] using hω)

/-- If the ambient labelling is vertex compatible and satisfies the propagator-power relation,
the external fields of every connected, superficially divergent subgraph lie in
`T.renormalizationStructures d`. -/
theorem IsVertexCompatible.externalFields_subgraph_mem_renormalizationStructures
    [Fintype E(G)] [Fintype L] [DecidableEq V(G)] (h : g.IsVertexCompatible attach)
    (hK : K ≤ G) (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : g.HasPropagatorPowers d ν)
    (hω : 0 ≤ g.superficialDegreeOn d ν K) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  exact GraphLabeling.externalFields_subgraph_mem_renormalizationStructures hK
    (fun v => (isVertexCompatible_iff ..).mp h (Set.inclusion hK.vertexSet_mono v))
    hc (hν.subgraph hK) hω

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
