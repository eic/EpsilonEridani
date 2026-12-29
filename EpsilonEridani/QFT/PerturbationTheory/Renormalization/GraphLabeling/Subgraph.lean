/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Isomorphism
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
import EpsilonEridani.Mathematics.Graph.Component
import EpsilonEridani.Mathematics.Data.Sym.Sym2
import EpsilonEridani.Mathematics.Graph.Subgraph
import TauCeti.Data.Fintype.Fiber
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Data.Multiset.Filter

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
/-- Boundary labels tagged by their ambient leg or omitted internal line. Two equal labels
from the same omitted line occur twice when both ends carry that label. -/
noncomputable def subgraphLegSources [Fintype E(G)] [Fintype L] (K : Graph α β) :
    Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
  g.legSourcesOn attach E(K) {v | (v : α) ∈ V(K)}

/-- The attachment and field multiset of the boundary, with one occurrence per retained end. -/
noncomputable def subgraphLegLabels [Fintype E(G)] [Fintype L] (K : Graph α β) :
    Multiset (V(G) × F) :=
  (g.subgraphLegSources attach K).map Prod.snd

/-- The boundary selects the vertices of the subgraph and omits its internal lines. -/
theorem subgraphLegSources_def [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.subgraphLegSources attach K = g.legSourcesOn attach E(K) {v | (v : α) ∈ V(K)} := (rfl)

/-- The boundary labels are the projection that drops the sources. -/
theorem subgraphLegLabels_def [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.subgraphLegLabels attach K = (g.subgraphLegSources attach K).map Prod.snd := (rfl)

open Classical in
/-- The boundary labels consist of retained attachments from omitted lines and ambient legs. -/
theorem subgraphLegLabels_eq_filter [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.subgraphLegLabels attach K =
      (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind
        fun e => (g.endFields e).toMultiset) +
        univ.val.map fun l => (attach l, g.legField l)).filter fun p => (p.1 : α) ∈ V(K) := by
  rw [subgraphLegLabels_def, subgraphLegSources_def, legSourcesOn_def]
  refine (Multiset.filter_map (p := fun p : V(G) × F => (p.1 : α) ∈ V(K)) Prod.snd _).symm.trans ?_
  simp [Multiset.map_bind, Multiset.map_map]

/-- A boundary label is a retained end of an omitted line or a retained ambient external leg. -/
@[simp]
theorem mem_subgraphLegLabels [Fintype E(G)] [Fintype L] {p : V(G) × F} :
    p ∈ g.subgraphLegLabels attach K ↔ (p.1 : α) ∈ V(K) ∧
      ((∃ e : E(G), (e : β) ∉ E(K) ∧ p ∈ g.endFields e) ∨
       ∃ l, (attach l, g.legField l) = p) := by
  classical
  simp only [subgraphLegLabels_eq_filter, Multiset.mem_filter, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Sym2.mem_toMultiset]
  exact and_comm

/-- A tagged ambient leg occurs at exactly its retained attachment and field. -/
@[simp]
theorem inl_mem_subgraphLegSources [Fintype E(G)] [Fintype L] {a : L} {p : V(G) × F} :
    (Sum.inl a, p) ∈ g.subgraphLegSources attach K ↔
      p = (attach a, g.legField a) ∧ (p.1 : α) ∈ V(K) := by
  classical
  simp [subgraphLegSources_def, legSourcesOn_def, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map,
    eq_comm (a := p)]

/-- A tagged internal end occurs when its line is omitted and its vertex is retained. -/
@[simp]
theorem inr_mem_subgraphLegSources [Fintype E(G)] [Fintype L] {e : E(G)} {p : V(G) × F} :
    (Sum.inr e, p) ∈ g.subgraphLegSources attach K ↔
      ((e : β) ∉ E(K) ∧ p ∈ g.endFields e) ∧ (p.1 : α) ∈ V(K) := by
  classical
  simp [subgraphLegSources_def, legSourcesOn_def, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map]

open Classical in
/-- Each retained ambient leg contributes one occurrence of its tagged label. -/
@[simp]
theorem count_inl_subgraphLegSources [Fintype E(G)] [Fintype L] (a : L)
    (ha : (attach a : α) ∈ V(K)) :
    (g.subgraphLegSources attach K).count (Sum.inl a, (attach a, g.legField a)) = 1 := by
  rw [subgraphLegSources_def, legSourcesOn_def, Multiset.count_filter_of_pos
    (a := (Sum.inl a, (attach a, g.legField a))) ha, Multiset.count_add, Multiset.count_bind,
    ← Finset.sum_eq_multiset_sum,
    Finset.sum_eq_zero (fun e _ => Multiset.count_eq_zero_of_notMem (by simp [Multiset.mem_map])),
    zero_add]
  have hinj : Function.Injective (fun l : L =>
      ((Sum.inl l, (attach l, g.legField l)) : (L ⊕ E(G)) × (V(G) × F))) :=
    fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)
  simp [Multiset.count_map_eq_count' _ _ hinj a]

open Classical in
/-- Each retained label of an omitted line occurs with its original endpoint multiplicity. -/
@[simp]
theorem count_inr_subgraphLegSources [Fintype E(G)] [Fintype L] (e : E(G)) (p : V(G) × F)
    (he : (e : β) ∉ E(K)) (hp : (p.1 : α) ∈ V(K)) :
    (g.subgraphLegSources attach K).count (Sum.inr e, p) =
      (g.endFields e).toMultiset.count p := by
  rw [subgraphLegSources_def, legSourcesOn_def,
    Multiset.count_filter_of_pos (a := (Sum.inr e, p)) hp, Multiset.count_add]
  have hLegs : (Sum.inr e, p) ∉ (univ : Finset L).val.map
      (fun l => (Sum.inl l, (attach l, g.legField l))) := by
    simp [Multiset.mem_map]
  rw [Multiset.count_eq_zero_of_notMem hLegs, add_zero, Multiset.count_bind,
    ← Finset.sum_eq_multiset_sum]
  rw [Finset.sum_eq_single e]
  · exact Multiset.count_map_eq_count' _ _ (fun _ _ h => (Prod.mk.inj h).2) _
  · intro e' _ hne
    exact Multiset.count_eq_zero_of_notMem (by simp [Multiset.mem_map, hne])
  · simp [he]

open Classical in
/-- The subgraph's legs are occurrences of the tagged boundary labels. -/
noncomputable abbrev SubgraphLeg [Fintype E(G)] [Fintype L] (K : Graph α β) :=
  (g.subgraphLegSources attach K).ToType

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
    l.index < (g.subgraphLegSources attach K).count (l.source, l.label) :=
  Fin.isLt l.2

open Classical in
/-- Boundary occurrences are determined by their source, label, and index. -/
@[ext]
theorem SubgraphLeg.ext {g : GraphLabeling T G L} {attach : L → V(G)}
    [Fintype E(G)] [Fintype L] {l r : g.SubgraphLeg attach K}
    (hs : l.source = r.source) (hl : l.label = r.label) (hi : l.index = r.index) : l = r := by
  exact (Multiset.coeEmbedding _).injective (Prod.ext (Prod.ext hs hl) hi)

private theorem SubgraphLeg.source_label_eq_coe {g : GraphLabeling T G L}
    {attach : L → V(G)} [Fintype E(G)] [Fintype L] (l : g.SubgraphLeg attach K) :
    (l.source, l.label) = (l : (L ⊕ E(G)) × (V(G) × F)) := (rfl)

open Classical in
private theorem SubgraphLeg.source_label_mem {g : GraphLabeling T G L}
    {attach : L → V(G)} [Fintype E(G)] [Fintype L] (l : g.SubgraphLeg attach K) :
    (l.source, l.label) ∈ g.subgraphLegSources attach K := by
  rw [l.source_label_eq_coe]
  exact Multiset.coe_mem

open Classical in
/-- The index of a constructed occurrence is its supplied index. -/
@[simp]
theorem SubgraphLeg.index_mkToType [Fintype E(G)] [Fintype L]
    (p : (L ⊕ E(G)) × (V(G) × F)) (i : Fin ((g.subgraphLegSources attach K).count p)) :
    SubgraphLeg.index (g := g) (attach := attach) (K := K)
      ((g.subgraphLegSources attach K).mkToType p i) = i.val := (rfl)

open Classical in
/-- The source of a constructed occurrence is its tag. -/
@[simp]
theorem SubgraphLeg.source_mkToType [Fintype E(G)] [Fintype L]
    (p : (L ⊕ E(G)) × (V(G) × F)) (i : Fin ((g.subgraphLegSources attach K).count p)) :
    SubgraphLeg.source (g := g) (attach := attach) (K := K)
      ((g.subgraphLegSources attach K).mkToType p i) = p.1 := (rfl)

open Classical in
/-- The label of a constructed occurrence is its vertex and field. -/
@[simp]
theorem SubgraphLeg.label_mkToType [Fintype E(G)] [Fintype L]
    (p : (L ⊕ E(G)) × (V(G) × F)) (i : Fin ((g.subgraphLegSources attach K).count p)) :
    SubgraphLeg.label (g := g) (attach := attach) (K := K)
      ((g.subgraphLegSources attach K).mkToType p i) = p.2 := (rfl)

open Classical in
/-- Attachment of a subgraph leg to its retained vertex. -/
noncomputable def subgraphAttach [Fintype E(G)] [Fintype L] (K : Graph α β)
    (l : g.SubgraphLeg attach K) : V(K) :=
  ⟨l.label.1.val, by
    have hm := l.source_label_mem
    rw [subgraphLegSources_def, legSourcesOn_def, Multiset.mem_filter] at hm
    exact hm.2⟩

private theorem endFields_mem_vertexSet (hK : K ≤ G) (e : E(K)) {p : V(G) × F}
    (hp : p ∈ g.endFields (Set.inclusion hK.edgeSet_mono e)) : (p.1 : α) ∈ V(K) := by
  have hinc : G.Inc e p.1 := by
    apply (G.mem_edgeEnds_iff (Set.inclusion hK.edgeSet_mono e) p.1).mp
    rw [← g.endFields_map_fst]
    exact Sym2.mem_map.mpr ⟨p, hp, rfl⟩
  exact ((hK.inc_congr e.property).mpr hinc).vertex_mem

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
theorem subgraph_endFields_map [Fintype E(G)] [Fintype L] (hK : K ≤ G) (e : E(K)) :
    ((g.subgraph attach hK).endFields e).map
        (Prod.map (Set.inclusion hK.vertexSet_mono) id) =
      g.endFields (Set.inclusion hK.edgeSet_mono e) :=
  (g.restrictEndFields hK e).property

/-- Re-embedding a boundary attachment gives the vertex recorded by the occurrence. -/
@[simp]
theorem inclusion_subgraphAttach [Fintype E(G)] [Fintype L] (hV : V(K) ⊆ V(G))
    (l : g.SubgraphLeg attach K) :
    Set.inclusion hV (g.subgraphAttach attach K l) = l.label.1 := (rfl)

/-- The field of a boundary leg is the field recorded by the occurrence. -/
@[simp]
theorem subgraph_legField [Fintype E(G)] [Fintype L] (hK : K ≤ G) (l : g.SubgraphLeg attach K) :
    (g.subgraph attach hK).legField l = l.label.2 := (rfl)

/-- The vertex and field at a subgraph leg are the corresponding boundary label. -/
theorem subgraphAttach_legField [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) :
    (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
      (g.subgraph attach hK).legField l) = l.label := by
  simp

/-- A retained ambient leg keeps its original attachment and field. -/
theorem subgraphAttach_legField_of_leg [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {a : L} (ha : l.source = Sum.inl a) :
    (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
      (g.subgraph attach hK).legField l) = (attach a, g.legField a) := by
  rw [subgraphAttach_legField]
  classical
  have hm := l.source_label_mem
  rw [ha, g.inl_mem_subgraphLegSources attach] at hm
  exact hm.1

/-- A boundary leg from an internal line records an end of that omitted line. -/
theorem subgraphAttach_legField_of_edge [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {e : E(G)} (he : l.source = Sum.inr e) :
    (e : β) ∉ E(K) ∧
      (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
        (g.subgraph attach hK).legField l) ∈ g.endFields e := by
  rw [subgraphAttach_legField]
  classical
  have hm := l.source_label_mem
  rw [he, g.inr_mem_subgraphLegSources attach] at hm
  exact hm.1

open Classical in
/-- Enumerating boundary legs by source, ambient attachment and field recovers the tagged
boundary multiset, including all copies of repeated endpoint labels. -/
theorem map_univ_subgraphLegSources [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    (univ : Finset (g.SubgraphLeg attach K)).val.map
        (fun l => (l.source, (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
          (g.subgraph attach hK).legField l))) =
      g.subgraphLegSources attach K := by
  refine (Multiset.map_congr rfl fun l _ => ?_).trans (Multiset.map_univ_coe _)
  exact (congrArg (Prod.mk l.source) (g.subgraphAttach_legField attach hK l)).trans
    l.source_label_eq_coe

/-- The external field multiset of the subgraph is the field projection of its boundary. -/
@[simp]
theorem externalFields_subgraph [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    (g.subgraph attach hK).externalFields = g.boundaryFields attach K := by
  rw [externalFields_def, boundaryFields_def, fieldsOn_eq_map, ← subgraphLegSources_def]
  simpa only [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map (Prod.snd ∘ Prod.snd)) (g.map_univ_subgraphLegSources attach hK)

section RestrictionIsomorphisms

open Classical in
private noncomputable def subgraphSelfLegEquiv [Fintype E(G)] [Fintype L] :
    {e : g.SubgraphLeg attach G ≃ L // ∀ l,
      (Sum.inl (e l), (attach (e l), g.legField (e l))) = (l.source, l.label)} :=
  have h := Function.exists_equiv_of_map_univ_eq
    (u := fun l : g.SubgraphLeg attach G => (l.source, l.label))
    (v := fun l : L => (Sum.inl l, (attach l, g.legField l))) (by
      simp only [SubgraphLeg.source_label_eq_coe, Multiset.map_univ_coe]
      simp [subgraphLegSources_def, legSourcesOn_def])
  ⟨h.choose, congrFun h.choose_spec⟩

/-- Restricting to the full graph preserves the labelled graph. -/
noncomputable def subgraphSelfIso [Fintype E(G)] [Fintype L] :
    Iso (g.subgraph attach (le_refl G)) (g.subgraphAttach attach G) g attach := by
  let e := g.subgraphSelfLegEquiv attach
  refine ⟨Graph.Iso.refl G, e.val, fun _ => by simp, ?_, ?_, ?_⟩
  · intro a
    simpa [Graph.Iso.refl_edgeEquiv, Graph.Iso.refl_vertexEquiv, Sym2.equivCongr_apply,
      Set.inclusion_eq_id] using (g.subgraph_endFields_map attach (le_refl G) a).symm
  · exact fun l => congrArg (Prod.snd ∘ Prod.snd) (e.property l)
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

/-- Reindexing tagged multisets commutes with mapping each family member's labels. -/
private theorem map_bind_tagged {A B C D P Q : Type*} (s : Multiset A) (i : A → B)
    (ends : A → Multiset P) (ends' : B → Multiset Q) (tag : A → C) (tag' : B → D)
    (source : C → D) (label : P → Q)
    (ht : ∀ a ∈ s, source (tag a) = tag' (i a))
    (he : ∀ a ∈ s, (ends a).map label = ends' (i a)) :
    (s.bind fun a => (ends a).map fun p => (tag a, p)).map (Prod.map source label) =
      (s.map i).bind fun b => (ends' b).map fun p => (tag' b, p) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a ha => ?_
  rw [← he a ha]
  simp only [Multiset.map_map, Function.comp_def, Prod.map_apply', ht a ha]

open Classical in
/-- Nested restriction recovers the direct tagged boundary by including new internal ends and
recovering the ambient source of each intermediate leg. -/
theorem subgraphLegSources_nested [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    ((g.subgraph attach hK).subgraphLegSources (g.subgraphAttach attach K) J).map
        (Prod.map (Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono))
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
      g.subgraphLegSources attach J := by
  let i : E(K) ↪ E(G) := ⟨Set.inclusion hK.edgeSet_mono, Set.inclusion_injective _⟩
  have hImage : (univ.filter fun e : E(K) => (e : β) ∉ E(J)).map i =
      univ.filter (fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)) := by
    calc
      _ = (univ.map i).filter (fun e : E(G) => (e : β) ∉ E(J)) :=
        (Finset.filter_map (p := fun e : E(G) => (e : β) ∉ E(J))).symm
      _ = _ := by
        rw [Graph.IsSubgraph.map_univ_edgeInclusion hK]
        ext e
        simp
  let tag (e : E(G)) : Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
    (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)
  let legs : Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
    (univ : Finset L).val.map fun l => (Sum.inl l, (attach l, g.legField l))
  let p := fun x : (L ⊕ E(G)) × (V(G) × F) => (x.2.1 : α) ∈ V(J)
  have hEnds :
      ((univ.filter fun e : E(K) => (e : β) ∉ E(J)).val.bind fun e =>
        ((g.subgraph attach hK).endFields e).toMultiset.map fun x => (Sum.inr e, x)).map
        (Prod.map (g.subgraphSourceInclusion attach hK)
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
        (univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val.bind tag := by
    rw [← hImage, Finset.map_val]
    exact map_bind_tagged _ i (fun e => ((g.subgraph attach hK).endFields e).toMultiset)
      (fun e => (g.endFields e).toMultiset) Sum.inr Sum.inr
      (g.subgraphSourceInclusion attach hK) _ (fun _ _ => rfl) (fun e _ => by
        rw [← Sym2.toMultiset_map, g.subgraph_endFields_map attach hK e]
        rfl)
  have hLegs :
      (univ.val.map fun l : g.SubgraphLeg attach K =>
        (Sum.inl l, (g.subgraphAttach attach K l, (g.subgraph attach hK).legField l))).map
        (Prod.map (g.subgraphSourceInclusion attach hK)
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
        g.subgraphLegSources attach K := by
    simpa only [Multiset.map_map, Function.comp_def, Prod.map_apply', subgraphSourceInclusion,
      Sum.elim_inl, id_eq] using g.map_univ_subgraphLegSources attach hK
  have hFilter : (g.subgraphLegSources attach K).filter p =
      ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind tag + legs).filter p := by
    rw [subgraphLegSources_def, legSourcesOn_def, Multiset.filter_filter]
    exact Multiset.filter_congr fun _ _ => ⟨And.left, fun hx => ⟨hx, hJ.vertexSet_mono hx⟩⟩
  conv_lhs => rw [subgraphLegSources_def, legSourcesOn_def]
  refine (Multiset.filter_map (p := p)
    (Prod.map (g.subgraphSourceInclusion attach hK) (Prod.map (Set.inclusion hK.vertexSet_mono) id))
    _).symm.trans ?_
  rw [Multiset.map_add, hEnds, hLegs]
  calc
    _ = ((univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val.bind tag +
          ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind tag + legs)).filter p := by
      rw [Multiset.filter_add, hFilter, ← Multiset.filter_add]
    _ = (((univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val +
          (univ.filter fun e : E(G) => (e : β) ∉ E(K)).val).bind tag + legs).filter p := by
      rw [Multiset.add_bind, add_assoc]
    _ = g.subgraphLegSources attach J := by
      rw [Graph.IsSubgraph.omittedEdges_partition hJ, subgraphLegSources_def, legSourcesOn_def]
      rfl

open Classical in
private theorem SubgraphLeg.index_zero_of_inl [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) {a : L} (ha : l.source = Sum.inl a) : l.index = 0 := by
  have hm := (g.inl_mem_subgraphLegSources attach).mp
    (ha ▸ l.source_label_mem)
  have hi : l.index < (g.subgraphLegSources attach K).count (l.source, l.label) := l.index_lt_count
  have hv : (attach a : α) ∈ V(K) :=
    congrArg (fun p : V(G) × F => (p.1 : α) ∈ V(K)) hm.1 ▸ hm.2
  rw [ha, hm.1, g.count_inl_subgraphLegSources attach a hv] at hi
  omega

open Classical in
private theorem SubgraphLeg.index_lt_count_of_vertex_mem [Fintype E(G)] [Fintype L]
    {J : Graph α β} (hJ : J ≤ K) (l : g.SubgraphLeg attach K)
    (hv : (l.label.1 : α) ∈ V(J)) :
    l.index < (g.subgraphLegSources attach J).count (l.source, l.label) := by
  have hm := l.source_label_mem
  cases hs : l.source with
  | inl a =>
    have hl := (g.inl_mem_subgraphLegSources attach).mp (hs ▸ hm)
    have ha : (attach a : α) ∈ V(J) :=
      congrArg (fun p : V(G) × F => (p.1 : α) ∈ V(J)) hl.1 ▸ hv
    rw [hl.1, g.count_inl_subgraphLegSources attach a ha, l.index_zero_of_inl g attach hs]
    exact Nat.zero_lt_one
  | inr e =>
    have he := (g.inr_mem_subgraphLegSources attach).mp (hs ▸ hm)
    have hi := l.index_lt_count
    rw [hs, g.count_inr_subgraphLegSources attach e l.label he.1.1 he.2] at hi
    rwa [g.count_inr_subgraphLegSources attach e l.label (fun hj => he.1.1 (hJ.edgeSet_mono hj)) hv]

open Classical in
private theorem SubgraphLeg.source_ne_retained_edge [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach K) (hK : K ≤ G) (e : E(K)) :
    l.source ≠ Sum.inr (Set.inclusion hK.edgeSet_mono e) := by
  intro he
  have hm := l.source_label_mem
  rw [he, g.inr_mem_subgraphLegSources attach] at hm
  exact hm.1.1 e.property

private theorem inclusion_nestedLegLabel_of_leg [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J)
    {x : g.SubgraphLeg attach K} (hx : l.source = Sum.inl x) :
    Prod.map (Set.inclusion hK.vertexSet_mono) id l.label = x.label := by
  let k := g.subgraph attach hK
  let a := g.subgraphAttach attach K
  have hl := (k.subgraphAttach_legField a hJ l).symm.trans
    (k.subgraphAttach_legField_of_leg a hJ l hx)
  exact (congrArg (Prod.map (Set.inclusion hK.vertexSet_mono) id) hl).trans
    (g.subgraphAttach_legField attach hK x)

open Classical in
private noncomputable def subgraphSubgraphLegMap [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    g.SubgraphLeg attach J := by
  let k := g.subgraph attach hK
  let a := g.subgraphAttach attach K
  let label := Prod.map (Set.inclusion hK.vertexSet_mono) (@id F)
  refine (g.subgraphLegSources attach J).mkToType
    (g.subgraphSourceInclusion attach hK l.source, label l.label)
    ⟨Sum.elim SubgraphLeg.index (fun _ => l.index) l.source, ?_⟩
  have hv : ((label l.label).1 : α) ∈ V(J) := (k.subgraphAttach a J l).property
  cases hs : l.source with
  | inl x =>
    have hl : label l.label = x.label := g.inclusion_nestedLegLabel_of_leg attach hK hJ l hs
    simp only [subgraphSourceInclusion, Sum.elim_inl, hl]
    exact x.index_lt_count_of_vertex_mem g attach hJ (hl ▸ hv)
  | inr e =>
    have he := k.subgraphAttach_legField_of_edge a hJ l hs
    have hi := l.index_lt_count
    rw [hs, k.count_inr_subgraphLegSources a e l.label he.1 hv] at hi
    simp only [subgraphSourceInclusion, Sum.elim_inr, Function.comp_apply,
      g.count_inr_subgraphLegSources attach (Set.inclusion hK.edgeSet_mono e) _ he.1 hv,
      ← g.subgraph_endFields_map attach hK e, Sym2.toMultiset_map]
    rw [Multiset.count_map_eq_count' _ _
      ((Set.inclusion_injective hK.vertexSet_mono).prodMap Function.injective_id)]
    exact hi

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
  simp only [subgraphSubgraphLegMap, SubgraphLeg.source_mkToType] at hs
  simp only [subgraphSubgraphLegMap, SubgraphLeg.label_mkToType] at hp
  simp only [subgraphSubgraphLegMap, SubgraphLeg.index_mkToType] at hi
  have hSame : l.source = r.source := by
    cases hls : l.source with
    | inl x =>
      cases hrs : r.source with
      | inl y =>
        have hx := g.inclusion_nestedLegLabel_of_leg attach hK hJ l hls
        have hy := g.inclusion_nestedLegLabel_of_leg attach hK hJ r hrs
        have hxy : x.label = y.label := hx.symm.trans (hp.trans hy)
        exact congrArg Sum.inl (SubgraphLeg.ext
          (by simpa only [hls, hrs, subgraphSourceInclusion, Sum.elim_inl] using hs) hxy
          (by simpa only [hls, hrs, Sum.elim_inl] using hi))
      | inr e =>
        exact (x.source_ne_retained_edge g attach hK e
          (by simpa only [hls, hrs, subgraphSourceInclusion, Sum.elim_inl, Sum.elim_inr,
            Function.comp_apply] using hs)).elim
    | inr e =>
      cases hrs : r.source with
      | inl y =>
        exact (y.source_ne_retained_edge g attach hK e
          (by simpa only [hls, hrs, subgraphSourceInclusion, Sum.elim_inl, Sum.elim_inr,
            Function.comp_apply] using hs.symm)).elim
      | inr e' =>
        exact congrArg Sum.inr (Set.inclusion_injective hK.edgeSet_mono
          (Sum.inr.inj (by simpa only [hls, hrs, subgraphSourceInclusion, Sum.elim_inr,
            Function.comp_apply] using hs)))
  refine SubgraphLeg.ext hSame (hlab hp) ?_
  cases hls : l.source with
  | inl x =>
    rw [l.index_zero_of_inl k a hls, r.index_zero_of_inl k a (hSame.symm.trans hls)]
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
    rw [Multiset.card_coe, Multiset.card_coe, ← g.subgraphLegSources_nested attach hK hJ,
      Multiset.card_map]
  exact ⟨Equiv.ofBijective (g.subgraphSubgraphLegMap attach hK hJ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨g.subgraphSubgraphLegMap_injective attach hK hJ, hcard⟩), fun _ => ⟨rfl, rfl⟩⟩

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
    have hRefl : ⇑((Equiv.refl V(J)).prodCongr (Equiv.refl F)) = id := by
      funext p
      simp
    simp only [Graph.Iso.refl_edgeEquiv, Graph.Iso.refl_vertexEquiv, Equiv.refl_apply,
      Sym2.equivCongr_apply, hRefl]
    rw [congrFun Sym2.map_id, id_eq]
    apply Sym2.map.injective
      (Function.Injective.prodMap (Set.inclusion_injective (hJ.trans hK).vertexSet_mono)
        (@Function.injective_id F))
    have hMap : Prod.map (Set.inclusion (hJ.trans hK).vertexSet_mono) (@id F) =
        Prod.map (Set.inclusion hK.vertexSet_mono) id ∘
          Prod.map (Set.inclusion hJ.vertexSet_mono) id := by
      funext p
      simp only [Function.comp_apply, Prod.map_apply', id_eq, Set.inclusion_inclusion]
    calc
      _ = g.endFields (Set.inclusion (hJ.trans hK).edgeSet_mono edge) :=
        g.subgraph_endFields_map attach (hJ.trans hK) edge
      _ = _ := by
        rw [hMap, ← Sym2.map_map,
          (g.subgraph attach hK).subgraph_endFields_map (g.subgraphAttach attach K) hJ,
          g.subgraph_endFields_map attach hK,
          Set.inclusion_inclusion hJ.edgeSet_mono hK.edgeSet_mono]
  · exact fun l => congrArg (Prod.snd ∘ Prod.snd) (e.property l).1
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

open Classical in
/-- Relabelling transports the tagged boundary multiset to that of the mapped subgraph. -/
theorem Iso.subgraphLegSources_map [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    (g.subgraphLegSources attach S.val).map
        (Prod.map (Sum.map f.legEquiv f.edgeEquiv) (f.vertexEquiv.prodCongr (Equiv.refl F))) =
      h.subgraphLegSources attach' (f.toIso.mapSubgraph S) := by
  have hEdges :
      (univ.filter fun e : E(G) => (e : β) ∉ E(S.val)).map f.edgeEquiv.toEmbedding =
        univ.filter (fun e : E(H) => (e : β') ∉ E(f.toIso.mapSubgraph S)) := by
    rw [← Finset.map_univ_equiv f.edgeEquiv, Finset.filter_map]
    simp
  let m := Prod.map (Sum.map f.legEquiv f.edgeEquiv) (f.vertexEquiv.prodCongr (Equiv.refl F))
  have hEnds :
      ((univ.filter fun e : E(G) => (e : β) ∉ E(S.val)).val.bind fun e =>
        (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)).map m =
      (univ.filter fun e : E(H) => (e : β') ∉ E(f.toIso.mapSubgraph S)).val.bind
        (fun e => (h.endFields e).toMultiset.map fun p => (Sum.inr e, p)) := by
    rw [← hEdges, Finset.map_val]
    exact map_bind_tagged _ f.edgeEquiv (fun e => (g.endFields e).toMultiset)
      (fun e => (h.endFields e).toMultiset) Sum.inr Sum.inr _ _ (fun _ _ => rfl) (fun e _ => by
        rw [← Sym2.toMultiset_map]
        rw [← Sym2.equivCongr_apply, ← f.endFields_eq e])
  have hLegs :
      ((univ : Finset L).val.map fun l => (Sum.inl l, (attach l, g.legField l))).map m =
      (univ : Finset L').val.map fun l => (Sum.inl l, (attach' l, h.legField l)) := by
    rw [← Finset.map_univ_equiv f.legEquiv, Finset.map_val]
    simpa only [Multiset.bind_singleton, Multiset.map_singleton, Equiv.coe_toEmbedding] using
      (map_bind_tagged (univ : Finset L).val f.legEquiv
        (fun l => {(attach l, g.legField l)}) (fun l => {(attach' l, h.legField l)})
        Sum.inl Sum.inl (Sum.map f.legEquiv f.edgeEquiv)
        (f.vertexEquiv.prodCongr (Equiv.refl F)) (fun _ _ => rfl) (fun l _ => by
          simp [f.attach_eq]))
  rw [subgraphLegSources_def, subgraphLegSources_def, legSourcesOn_def, legSourcesOn_def,
    ← hLegs, ← hEnds, ← Multiset.map_add, Multiset.filter_map]
  exact congrArg (Multiset.map m) (Multiset.filter_congr fun p _ => by simp [m])

open Classical in
private noncomputable def Iso.subgraphLegEquiv [Fintype E(G)] [Fintype E(H)] [Fintype L]
    [Fintype L'] (f : Iso g attach h attach') (S : Set.Iic G) :
    {e : g.SubgraphLeg attach S.val ≃ h.SubgraphLeg attach' (f.toIso.mapSubgraph S) // ∀ l,
      ((e l).source, (e l).label) =
        (Sum.map f.legEquiv f.edgeEquiv l.source,
          (f.vertexEquiv.prodCongr (Equiv.refl F)) l.label) ∧ (e l).index = l.index} := by
  let m := (f.legEquiv.sumCongr f.edgeEquiv).prodCongr
    (f.vertexEquiv.prodCongr (Equiv.refl F))
  have hm : (g.subgraphLegSources attach S.val).map m =
      h.subgraphLegSources attach' (f.toIso.mapSubgraph S) := f.subgraphLegSources_map S
  let e : g.SubgraphLeg attach S.val ≃ h.SubgraphLeg attach' (f.toIso.mapSubgraph S) :=
    Equiv.sigmaCongr m fun p => finCongr (by
      rw [← hm, Multiset.count_map_eq_count' _ _ m.injective])
  exact ⟨e, fun _ => ⟨rfl, rfl⟩⟩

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
      (Function.Injective.prodMap
        (Set.inclusion_injective (f.toIso.mapSubgraph_le S).vertexSet_mono)
        (@Function.injective_id F))
    rw [subgraph_endFields_map, he, Sym2.equivCongr_apply, Sym2.map_map]
    have hMap : Prod.map (Set.inclusion (f.toIso.mapSubgraph_le S).vertexSet_mono) (@id F) ∘
        ((f.toIso.subgraphIso S).vertexEquiv.prodCongr (Equiv.refl F)) =
        (f.vertexEquiv.prodCongr (Equiv.refl F)) ∘ Prod.map
          (Set.inclusion S.property.vertexSet_mono) id := by
      funext p
      exact Prod.ext (hv p.1) rfl
    rw [hMap, ← Sym2.map_map, subgraph_endFields_map]
    simpa only [Sym2.equivCongr_apply] using f.endFields_eq
      (Set.inclusion S.property.edgeSet_mono edge)
  · exact fun l => congrArg (Prod.snd ∘ Prod.snd) (e.property l).1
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
private theorem SubgraphLeg.source_cast [Fintype E(G)] [Fintype L]
    {K J : Graph α β} (h : K = J) (l : g.SubgraphLeg attach K) :
    SubgraphLeg.source (g := g) (attach := attach) (K := J)
      (Multiset.cast (congrArg (g.subgraphLegSources attach) h) l) = l.source := (rfl)

open Classical in
private theorem SubgraphLeg.label_cast [Fintype E(G)] [Fintype L]
    {K J : Graph α β} (h : K = J) (l : g.SubgraphLeg attach K) :
    SubgraphLeg.label (g := g) (attach := attach) (K := J)
      (Multiset.cast (congrArg (g.subgraphLegSources attach) h) l) = l.label := (rfl)

open Classical in
private theorem SubgraphLeg.index_cast [Fintype E(G)] [Fintype L]
    {K J : Graph α β} (h : K = J) (l : g.SubgraphLeg attach K) :
    SubgraphLeg.index (g := g) (attach := attach) (K := J)
      (Multiset.cast (congrArg (g.subgraphLegSources attach) h) l) = l.index := (rfl)

open Classical in
/-- Identity relabelling fixes each boundary occurrence. -/
@[simp]
theorem Iso.refl_subgraph_legEquiv [Fintype E(G)] [Fintype L] (S : Set.Iic G)
    (l : g.SubgraphLeg attach S.val) :
    let hS : (Iso.refl g attach).toIso.mapSubgraph S = S.val := by
      rw [Iso.refl_toIso, Graph.Iso.mapSubgraph_refl]
    Multiset.cast (congrArg (g.subgraphLegSources attach) hS)
      (((Iso.refl g attach).subgraph S).legEquiv l) = l := by
  intro hS
  apply SubgraphLeg.ext
  · rw [SubgraphLeg.source_cast hS]
    simp [Graph.Iso.refl_edgeEquiv]
  · rw [SubgraphLeg.label_cast hS]
    simp [Graph.Iso.refl_vertexEquiv]
  · rw [SubgraphLeg.index_cast hS]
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
      exact congrArg f'.toIso.mapSubgraph
        (Subtype.ext (Graph.Iso.coe_subgraphOrderIso_apply f.toIso S))
    Multiset.cast (congrArg (k.subgraphLegSources attach'') hS)
      (((f.trans f').subgraph S).legEquiv l) =
      (f'.subgraph S').legEquiv ((f.subgraph S).legEquiv l) := by
  intro S' hS
  apply SubgraphLeg.ext
  · rw [SubgraphLeg.source_cast hS]
    simp only [Iso.subgraph_legEquiv_source, Iso.trans_legEquiv, Iso.trans_toIso,
      Graph.Iso.trans_edgeEquiv]
    cases l.source <;> rfl
  · rw [SubgraphLeg.label_cast hS]
    simp [Graph.Iso.trans_vertexEquiv]
  · rw [SubgraphLeg.index_cast hS]
    simp only [Iso.subgraph_legEquiv_index]

end RestrictionIsomorphisms

section IncidentFields

variable [Fintype E(G)] [Fintype L]
variable [DecidableEq V(G)] [DecidableEq V(K)]

open Classical in
private theorem subgraph_internalFields [Fintype E(K)] (hK : K ≤ G) (v : V(K)) :
    (univ : Finset E(K)).val.bind
        (fun e => (((g.subgraph attach hK).endFields e).toMultiset.filter
          fun p => p.1 = v).map Prod.snd) =
      (univ.filter fun e : E(G) => (e : β) ∈ E(K)).val.bind
        (fun e => ((g.endFields e).toMultiset.filter
          fun p => p.1 = Set.inclusion hK.vertexSet_mono v).map Prod.snd) := by
  classical
  rw [← Graph.IsSubgraph.map_univ_edgeInclusion hK, Finset.map_val, Multiset.bind_map]
  apply Multiset.bind_congr
  intro e _
  simp only [Function.Embedding.coeFn_mk]
  rw [← g.subgraph_endFields_map attach hK e, Sym2.toMultiset_map,
    Multiset.filter_map, Multiset.map_map]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    (Set.inclusion_injective hK.vertexSet_mono).eq_iff]

private theorem subgraph_externalFields_at (hK : K ≤ G) (v : V(K)) :
    (((univ : Finset (g.SubgraphLeg attach K)).filter
        fun l => g.subgraphAttach attach K l = v).val.map (g.subgraph attach hK).legField) =
      ((g.subgraphLegLabels attach K).filter
        fun p => p.1 = Set.inclusion hK.vertexSet_mono v).map Prod.snd := by
  classical
  rw [subgraphLegLabels_def]
  have h := congrArg (fun m : Multiset ((L ⊕ E(G)) × (V(G) × F)) =>
    ((m.map Prod.snd).filter fun p => p.1 = Set.inclusion hK.vertexSet_mono v).map Prod.snd)
    (g.map_univ_subgraphLegSources attach hK)
  simpa only [Multiset.filter_map, Multiset.map_map, Function.comp_def,
    (Set.inclusion_injective hK.vertexSet_mono).eq_iff, Finset.filter_val] using h

/-- At each retained vertex the subgraph sees exactly the original incident fields.
The ends of omitted lines enter its external-leg contribution. -/
@[simp]
theorem incidentFields_subgraph [Fintype E(K)] (hK : K ≤ G) (v : V(K)) :
    (g.subgraph attach hK).incidentFields (g.subgraphAttach attach K) v =
      g.incidentFields attach (Set.inclusion hK.vertexSet_mono v) := by
  classical
  let u := Set.inclusion hK.vertexSet_mono v
  have hBoundary : ((g.subgraphLegLabels attach K).filter
      fun p => p.1 = u).map Prod.snd = g.fieldsOn attach E(K) {u} := by
    rw [subgraphLegLabels_def, fieldsOn_eq_map, subgraphLegSources_def, legSourcesOn_def,
      legSourcesOn_def, Multiset.filter_map, Multiset.filter_filter, Multiset.map_map]
    congr 1
    refine @Multiset.filter_congr _ _ _ _ (fun _ => Classical.propDecidable _) _ fun p _ => ?_
    rw [Set.mem_singleton_iff]
    exact ⟨And.left, fun hp => ⟨hp, hp.symm ▸ v.property⟩⟩
  let fields := fun e : E(G) => ((g.endFields e).toMultiset.filter
    fun p => p.1 = u).map Prod.snd
  let legs := ((univ.filter fun l => attach l = u).val.map g.legField)
  let edges : Multiset E(G) := univ.val
  let retained := fun e : E(G) => (e : β) ∈ E(K)
  rw [incidentFields_def, incidentFields_def, g.subgraph_internalFields attach hK v,
    g.subgraph_externalFields_at attach hK v, hBoundary, fieldsOn_def]
  simp only [Set.mem_singleton_iff]
  calc
    (edges.filter retained).bind fields + ((edges.filter fun e => ¬retained e).bind fields + legs)
        = ((edges.filter retained + edges.filter fun e => ¬retained e).bind fields) + legs := by
          rw [Multiset.add_bind, add_assoc]
    _ = edges.bind fields + legs := by rw [Multiset.filter_add_not]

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
  simp only [← g.subgraph_endFields_map attach hK e, Sym2.toMultiset_map, Multiset.map_map,
    Function.comp_def, Prod.map_snd, id_eq]

/-- Retained lines have the same effective propagator powers in the subgraph. -/
theorem HasPropagatorPowers.subgraph [Fintype E(G)] [Fintype L] {d : ℕ} {ν : β → ℝ}
    (h : g.HasPropagatorPowers d ν) (hK : K ≤ G) :
    (g.subgraph attach hK).HasPropagatorPowers d ν :=
  (hasPropagatorPowers_subgraph_iff hK d ν).mpr fun e =>
    (g.hasPropagatorPowers_iff d ν).mp h (Set.inclusion hK.edgeSet_mono e)

/-- A connected, superficially divergent subgraph has external fields allowed by power counting
when the ambient labelling is compatible at its retained vertices and the powers in the degree
satisfy the propagator-power relation on its retained lines. A compatible labelling of the
contraction in the same theory also requires a vertex type in `T.vertices` with these fields. -/
theorem externalFields_subgraph_mem_renormalizationStructures
    [Fintype E(G)] [Fintype L] [DecidableEq V(G)] (hK : K ≤ G)
    (h : ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
      (g.vertexType u).val.fields = g.incidentFields attach u)
    (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : (g.subgraph attach hK).HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
  have := hc.finite_connectedComponent
  have := EpsilonEridani.Graph.finite_vertices (K := K)
  let _ := Fintype.ofFinite V(K)
  exact ((isVertexCompatible_subgraph_iff hK).mpr h).externalFields_mem_renormalizationStructures
    hc d ν hν (by simpa only [finsum_eq_sum_of_fintype] using hω)

/-- A compatible ambient labelling and propagator powers restrict to the power-counting
criterion on a connected, superficially divergent subgraph. -/
theorem IsVertexCompatible.externalFields_subgraph_mem_renormalizationStructures
    [Fintype E(G)] [Fintype L] [DecidableEq V(G)] (h : g.IsVertexCompatible attach)
    (hK : K ≤ G) (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : g.HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  exact GraphLabeling.externalFields_subgraph_mem_renormalizationStructures hK
    (fun v => (isVertexCompatible_iff ..).mp h (Set.inclusion hK.vertexSet_mono v))
    hc (hν.subgraph hK) hω

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
