/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Isomorphism
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
import EpsilonEridani.Mathematics.Data.Finset.Inclusion
import EpsilonEridani.Mathematics.Data.Multiset.Filter
import EpsilonEridani.Mathematics.Data.Sym.Sym2
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Multiset.Fintype

/-!
# Inherited labels and power counting for subgraphs

A subgraph inherits the interaction vertices and internal line labels of its ambient graph.
Its external legs are the ambient external legs at retained vertices and the ends of omitted
internal lines at those vertices. An omitted line with both ends retained contributes two
legs, including when those ends carry identical labels.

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
  (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind
    fun e => (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)) +
    univ.val.map fun l => (Sum.inl l, (attach l, g.legField l))).filter
      fun p => (p.2.1 : α) ∈ V(K)

/-- The attachment and field multiset of the boundary, with one occurrence per retained end. -/
noncomputable def subgraphLegLabels [Fintype E(G)] [Fintype L] (K : Graph α β) :
    Multiset (V(G) × F) :=
  (g.subgraphLegSources attach K).map Prod.snd

open Classical in
/-- The boundary labels consist of retained attachments from omitted lines and ambient legs. -/
theorem subgraphLegLabels_eq_filter [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.subgraphLegLabels attach K =
      (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind
        fun e => (g.endFields e).toMultiset) +
        univ.val.map fun l => (attach l, g.legField l)).filter fun p => (p.1 : α) ∈ V(K) := by
  rw [subgraphLegLabels, subgraphLegSources,
    EpsilonEridani.Multiset.map_filter_of_iff Prod.snd _
      (fun p : V(G) × F => (p.1 : α) ∈ V(K)) (fun _ => Iff.rfl)]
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
  simp [subgraphLegSources, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map, eq_comm (a := p)]

/-- A tagged internal end occurs when its line is omitted and its vertex is retained. -/
@[simp]
theorem inr_mem_subgraphLegSources [Fintype E(G)] [Fintype L] {e : E(G)} {p : V(G) × F} :
    (Sum.inr e, p) ∈ g.subgraphLegSources attach K ↔
      ((e : β) ∉ E(K) ∧ p ∈ g.endFields e) ∧ (p.1 : α) ∈ V(K) := by
  classical
  simp [subgraphLegSources, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map]

open Classical in
/-- Each retained ambient leg contributes one occurrence of its tagged label. -/
theorem count_inl_subgraphLegSources [Fintype E(G)] [Fintype L] (a : L)
    (ha : (attach a : α) ∈ V(K)) :
    (g.subgraphLegSources attach K).count (Sum.inl a, (attach a, g.legField a)) = 1 := by
  classical
  rw [subgraphLegSources, Multiset.count_filter_of_pos
    (p := fun x : (L ⊕ E(G)) × (V(G) × F) => (x.2.1 : α) ∈ V(K))
    (a := (Sum.inl a, (attach a, g.legField a))) ha, Multiset.count_add]
  have hZero : (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind fun e =>
      (g.endFields e).toMultiset.map fun p => (Sum.inr e, p))).count
      (Sum.inl a, (attach a, g.legField a)) = 0 := by
    simp [Multiset.mem_bind, Multiset.mem_map]
  rw [hZero, zero_add, Multiset.count_map_eq_count'
    (fun l : L => (Sum.inl l, (attach l, g.legField l))) _
    (fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)) a]
  simp

open Classical in
/-- Each retained label of an omitted line occurs with its original endpoint multiplicity. -/
theorem count_inr_subgraphLegSources [Fintype E(G)] [Fintype L] (e : E(G)) (p : V(G) × F)
    (he : (e : β) ∉ E(K)) (hp : (p.1 : α) ∈ V(K)) :
    (g.subgraphLegSources attach K).count (Sum.inr e, p) =
      (g.endFields e).toMultiset.count p := by
  classical
  rw [subgraphLegSources, Multiset.count_filter_of_pos
    (p := fun x : (L ⊕ E(G)) × (V(G) × F) => (x.2.1 : α) ∈ V(K))
    (a := (Sum.inr e, p)) hp, Multiset.count_add]
  have hZero : ((univ : Finset L).val.map fun l =>
      (Sum.inl l, (attach l, g.legField l))).count (Sum.inr e, p) = 0 := by
    simp [Multiset.mem_map]
  rw [hZero, add_zero, Multiset.count_bind]
  change (∑ e' ∈ univ.filter (fun e' : E(G) => (e' : β) ∉ E(K)),
      ((g.endFields e').toMultiset.map fun q => (Sum.inr e', q)).count (Sum.inr e, p)) = _
  rw [Finset.sum_eq_single_of_mem e (by simp [he])]
  · refine Multiset.count_map_eq_count' _ _ (fun x y h => congrArg Prod.snd h) _
  · intro e' _ hne
    simp [Multiset.mem_map, hne]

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

/-- Each boundary leg records a tagged occurrence in the boundary multiset. -/
theorem SubgraphLeg.source_label_mem {g : GraphLabeling T G L} {attach : L → V(G)}
    [Fintype E(G)] [Fintype L] (l : g.SubgraphLeg attach K) :
    (l.source, l.label) ∈ g.subgraphLegSources attach K := by
  classical
  exact Multiset.coe_mem (x := l)

open Classical in
/-- Attachment of a subgraph leg to its retained vertex. -/
noncomputable def subgraphAttach [Fintype E(G)] [Fintype L] (K : Graph α β)
    (l : g.SubgraphLeg attach K) : V(K) :=
  ⟨l.label.1.val, (Multiset.mem_filter.mp l.source_label_mem).2⟩

private theorem endFields_mem_vertexSet (hK : K ≤ G) (e : E(K)) {p : V(G) × F}
    (hp : p ∈ g.endFields (Set.inclusion hK.edgeSet_mono e)) : (p.1 : α) ∈ V(K) := by
  have hinc : G.Inc e p.1 := by
    apply (G.mem_edgeEnds_iff (Set.inclusion hK.edgeSet_mono e) p.1).mp
    rw [← g.endFields_map_fst]
    exact Sym2.mem_map.mpr ⟨p, hp, rfl⟩
  exact ((hK.inc_congr e.property).mpr hinc).vertex_mem

private noncomputable def restrictEndFields (hK : K ≤ G) (e : E(K)) : Sym2 (V(K) × F) :=
  (g.endFields (Set.inclusion hK.edgeSet_mono e)).pmap
    (fun p hp => (⟨p.1.val, hp⟩, p.2)) (fun _ => g.endFields_mem_vertexSet hK e)

private theorem restrictEndFields_map (hK : K ≤ G) (e : E(K)) :
    (g.restrictEndFields hK e).map (Prod.map (Set.inclusion hK.vertexSet_mono) id) =
      g.endFields (Set.inclusion hK.edgeSet_mono e) := by
  rw [restrictEndFields, Sym2.pmap_map]
  exact (Sym2.pmap_eq_map id _ _).trans (congrFun Sym2.map_id _)

/-- The labelling of a subgraph, with the original vertex types and internal endpoint fields. -/
noncomputable def subgraph [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    GraphLabeling T K (g.SubgraphLeg attach K) where
  vertexType v := g.vertexType (Set.inclusion hK.vertexSet_mono v)
  endFields := g.restrictEndFields hK
  endFields_map_fst e := by
    apply Sym2.map.injective (Set.inclusion_injective hK.vertexSet_mono)
    have h := congrArg (Sym2.map Prod.fst) (g.restrictEndFields_map hK e)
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
  g.restrictEndFields_map hK e

/-- Re-embedding a boundary attachment gives the vertex recorded by the occurrence. -/
@[simp]
theorem subgraphAttach_inclusion [Fintype E(G)] [Fintype L] (hV : V(K) ⊆ V(G))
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
  exact ((g.inl_mem_subgraphLegSources attach).mp (ha ▸ l.source_label_mem)).1

/-- A boundary leg from an internal line records an end of that omitted line. -/
theorem subgraphAttach_legField_of_edge [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {e : E(G)} (he : l.source = Sum.inr e) :
    (e : β) ∉ E(K) ∧
      (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
        (g.subgraph attach hK).legField l) ∈ g.endFields e := by
  rw [subgraphAttach_legField]
  exact ((g.inr_mem_subgraphLegSources attach).mp (he ▸ l.source_label_mem)).1

/-- Enumerating the boundary leg occurrences recovers their attachment and field multiset. -/
theorem subgraphLegLabels_eq_map [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    g.subgraphLegLabels attach K =
      (univ : Finset (g.SubgraphLeg attach K)).val.map
        (fun l => (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
          (g.subgraph attach hK).legField l)) := by
  classical
  simp only [subgraphAttach_legField, SubgraphLeg.label, subgraphLegLabels, ← Multiset.coe_mk]
  exact (Multiset.map_univ _ Prod.snd).symm

/-- The external field multiset of the subgraph is the field projection of its boundary. -/
@[simp]
theorem externalFields_subgraph [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    (g.subgraph attach hK).externalFields = (g.subgraphLegLabels attach K).map Prod.snd := by
  rw [externalFields_def]
  have h := congrArg (Multiset.map Prod.snd) (g.subgraphLegLabels_eq_map attach hK)
  rw [Multiset.map_map] at h
  exact h.symm

section RestrictionIsomorphisms

open Classical in
private noncomputable def legEquivOfSources {A B C : Type*} [Fintype A] [Fintype B]
    {a : A → C} {b : B → C} (h : univ.val.map a = univ.val.map b) :
    {e : A ≃ B // ∀ l, b (e l) = a l} :=
  let hEquiv := Function.exists_equiv_of_map_univ_eq h
  ⟨hEquiv.choose, congrFun hEquiv.choose_spec⟩

private theorem subgraphLegSources_eq_map [Fintype E(G)] [Fintype L] :
    (univ : Finset (g.SubgraphLeg attach K)).val.map (fun l => (l.source, l.label)) =
      g.subgraphLegSources attach K := by
  classical
  exact Multiset.map_univ_coe _

open Classical in
private noncomputable def subgraphSelfLegEquiv [Fintype E(G)] [Fintype L] :
    {e : g.SubgraphLeg attach G ≃ L // ∀ l,
      (Sum.inl (e l), (attach (e l), g.legField (e l))) = (l.source, l.label)} :=
  legEquivOfSources (a := fun l : g.SubgraphLeg attach G => (l.source, l.label))
    (b := fun l : L => (Sum.inl l, (attach l, g.legField l))) (by
      rw [g.subgraphLegSources_eq_map attach]
      simp [subgraphLegSources])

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
      ← g.subgraphAttach_inclusion attach (le_refl G).vertexSet_mono, Set.inclusion_eq_id] using hl

/-- The full restriction recovers the ambient external leg recorded by each occurrence. -/
@[simp]
theorem subgraphSelfIso_legEquiv_source [Fintype E(G)] [Fintype L]
    (l : g.SubgraphLeg attach G) :
    Sum.inl ((g.subgraphSelfIso attach).legEquiv l) = l.source :=
  congrArg Prod.fst ((g.subgraphSelfLegEquiv attach).property l)

private def subgraphSourceInclusion [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    g.SubgraphLeg attach K ⊕ E(K) → L ⊕ E(G) :=
  Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono)

open Classical in
private theorem subgraphLegSources_nested [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    ((g.subgraph attach hK).subgraphLegSources (g.subgraphAttach attach K) J).map
        (Prod.map (g.subgraphSourceInclusion attach hK)
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
      g.subgraphLegSources attach J := by
  let i : E(K) ↪ E(G) := ⟨Set.inclusion hK.edgeSet_mono, Set.inclusion_injective _⟩
  have hi : univ.map i = univ.filter (fun e : E(G) => (e : β) ∈ E(K)) :=
    EpsilonEridani.Finset.map_univ_inclusion hK.edgeSet_mono
  have hImage : (univ.filter fun e : E(K) => (e : β) ∉ E(J)).map i =
      univ.filter (fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)) := by
    calc
      _ = (univ.map i).filter (fun e : E(G) => (e : β) ∉ E(J)) :=
        (Finset.filter_map (p := fun e : E(G) => (e : β) ∉ E(J))).symm
      _ = _ := by
        rw [hi]
        ext e
        simp
  have hPartition : (univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val +
      (univ.filter fun e : E(G) => (e : β) ∉ E(K)).val =
        (univ.filter fun e : E(G) => (e : β) ∉ E(J)).val := by
    let kept := fun e : E(G) => (e : β) ∈ E(K)
    let cut := fun e : E(G) => (e : β) ∉ E(J)
    let edges : Multiset E(G) := univ.val
    calc
      _ = (edges.filter cut).filter kept + (edges.filter cut).filter (fun e => ¬kept e) := by
        simp only [Finset.filter_val, Multiset.filter_filter, kept, cut, edges]
        congr 1
        exact Multiset.filter_congr fun _ _ =>
          ⟨fun h => ⟨h, fun hj => h (hJ.edgeSet_mono hj)⟩, And.left⟩
      _ = _ := Multiset.filter_add_not kept _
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
    rw [← hImage, Finset.map_val, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun e _ => ?_
    dsimp only [tag, i, Function.Embedding.coeFn_mk]
    rw [← g.subgraph_endFields_map attach hK e, EpsilonEridani.Sym2.toMultiset_map]
    simp only [Multiset.map_map, Function.comp_def, Prod.map_apply', subgraphSourceInclusion,
      Sum.elim_inr, Function.comp_apply]
  have hLegs :
      (univ.val.map fun l : g.SubgraphLeg attach K =>
        (Sum.inl l, (g.subgraphAttach attach K l, (g.subgraph attach hK).legField l))).map
        (Prod.map (g.subgraphSourceInclusion attach hK)
          (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
        g.subgraphLegSources attach K := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun l _ => ?_).trans (g.subgraphLegSources_eq_map attach)
    simp only [Function.comp_apply, Prod.map_apply', subgraphSourceInclusion, Sum.elim_inl,
      id_eq, g.subgraphAttach_inclusion attach hK.vertexSet_mono, subgraph_legField, Prod.mk.eta]
  have hFilter : (g.subgraphLegSources attach K).filter p =
      ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind tag + legs).filter p := by
    rw [subgraphLegSources, Multiset.filter_filter]
    exact Multiset.filter_congr fun _ _ => ⟨And.left, fun hx => ⟨hx, hJ.vertexSet_mono hx⟩⟩
  rw [subgraphLegSources, EpsilonEridani.Multiset.map_filter_of_iff
    (Prod.map (g.subgraphSourceInclusion attach hK) (Prod.map (Set.inclusion hK.vertexSet_mono) id))
    (fun x => (x.2.1 : α) ∈ V(J)) p (fun _ => Iff.rfl), Multiset.map_add, hEnds, hLegs,
    Multiset.filter_add, hFilter, ← Multiset.filter_add]
  calc
    _ = (((univ.filter fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)).val +
          (univ.filter fun e : E(G) => (e : β) ∉ E(K)).val).bind tag + legs).filter p := by
      rw [Multiset.add_bind, add_assoc]
    _ = g.subgraphLegSources attach J := by rw [hPartition]; rfl

open Classical in
private noncomputable def subgraphSubgraphLegEquiv [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    {e : ((g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) ≃
        g.SubgraphLeg attach J // ∀ l,
      ((e l).source, (e l).label) =
        (g.subgraphSourceInclusion attach hK l.source,
          Prod.map (Set.inclusion hK.vertexSet_mono) id l.label)} :=
  legEquivOfSources
    (a := fun l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J =>
      (g.subgraphSourceInclusion attach hK l.source,
        Prod.map (Set.inclusion hK.vertexSet_mono) id l.label))
    (b := fun l : g.SubgraphLeg attach J => (l.source, l.label)) (by
      have hMap := congrArg (Multiset.map (Prod.map (g.subgraphSourceInclusion attach hK)
        (Prod.map (Set.inclusion hK.vertexSet_mono) id)))
        ((g.subgraph attach hK).subgraphLegSources_eq_map (g.subgraphAttach attach K) (K := J))
      rw [Multiset.map_map] at hMap
      exact hMap.trans ((g.subgraphLegSources_nested attach hK hJ).trans
        (g.subgraphLegSources_eq_map attach).symm))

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
  · exact fun l => congrArg (Prod.snd ∘ Prod.snd) (e.property l)
  · intro l
    rw [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
    apply Set.inclusion_injective (hJ.trans hK).vertexSet_mono
    rw [g.subgraphAttach_inclusion attach (hJ.trans hK).vertexSet_mono,
      ← Set.inclusion_comp_inclusion hJ.vertexSet_mono hK.vertexSet_mono,
      Function.comp_apply,
      (g.subgraph attach hK).subgraphAttach_inclusion (g.subgraphAttach attach K) hJ.vertexSet_mono]
    exact congrArg (Prod.fst ∘ Prod.snd) (e.property l)

/-- The nested restriction isomorphism recovers the source of an intermediate leg, or
embeds its intermediate internal line into the ambient graph. -/
@[simp]
theorem subgraphSubgraphIso_legEquiv_source [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K)
    (l : (g.subgraph attach hK).SubgraphLeg (g.subgraphAttach attach K) J) :
    ((g.subgraphSubgraphIso attach hK hJ).legEquiv l).source =
      Sum.elim SubgraphLeg.source (Sum.inr ∘ Set.inclusion hK.edgeSet_mono) l.source :=
  congrArg Prod.fst ((g.subgraphSubgraphLegEquiv attach hK hJ).property l)

variable {α' β' L' : Type*} {H : Graph α' β'} {g attach}
  {h : GraphLabeling T H L'} {attach' : L' → V(H)}

open Classical in
private theorem Iso.subgraphLegSources_map [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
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
    rw [← hEdges, Finset.map_val, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun edge _ => ?_
    simp only [Equiv.coe_toEmbedding, f.endFields_eq, Sym2.equivCongr_apply,
      EpsilonEridani.Sym2.toMultiset_map, Multiset.map_map, Function.comp_def, m,
      Prod.map_apply', Sum.map_inr]
  have hLegs :
      ((univ : Finset L).val.map fun l => (Sum.inl l, (attach l, g.legField l))).map m =
      (univ : Finset L').val.map fun l => (Sum.inl l, (attach' l, h.legField l)) := by
    rw [Multiset.map_map]
    refine Multiset.map_univ_val_eq_of_equiv f.legEquiv fun l => ?_
    simp [m, f.attach_eq]
  rw [subgraphLegSources, subgraphLegSources,
    EpsilonEridani.Multiset.map_filter_of_iff m _
      (fun p => (p.2.1 : α') ∈ V(f.toIso.mapSubgraph S)) (fun p => by simp [m]),
    Multiset.map_add, hEnds, hLegs]

open Classical in
private noncomputable def Iso.subgraphLegEquiv [Fintype E(G)] [Fintype E(H)] [Fintype L]
    [Fintype L'] (f : Iso g attach h attach') (S : Set.Iic G) :
    {e : g.SubgraphLeg attach S.val ≃ h.SubgraphLeg attach' (f.toIso.mapSubgraph S) // ∀ l,
      ((e l).source, (e l).label) =
        (Sum.map f.legEquiv f.edgeEquiv l.source,
          (f.vertexEquiv.prodCongr (Equiv.refl F)) l.label)} :=
  legEquivOfSources
    (a := fun l : g.SubgraphLeg attach S.val =>
      (Sum.map f.legEquiv f.edgeEquiv l.source,
        (f.vertexEquiv.prodCongr (Equiv.refl F)) l.label))
    (b := fun l : h.SubgraphLeg attach' (f.toIso.mapSubgraph S) => (l.source, l.label)) (by
      have hMap := congrArg (Multiset.map (Prod.map (Sum.map f.legEquiv f.edgeEquiv)
        (f.vertexEquiv.prodCongr (Equiv.refl F))))
        (g.subgraphLegSources_eq_map attach (K := S.val))
      rw [Multiset.map_map] at hMap
      exact hMap.trans ((f.subgraphLegSources_map S).trans
        (h.subgraphLegSources_eq_map attach').symm))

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
  · exact fun l => congrArg (Prod.snd ∘ Prod.snd) (e.property l)
  · intro l
    apply Set.inclusion_injective (f.toIso.mapSubgraph_le S).vertexSet_mono
    rw [hv]
    rw [g.subgraphAttach_inclusion attach S.property.vertexSet_mono,
      h.subgraphAttach_inclusion attach' (f.toIso.mapSubgraph_le S).vertexSet_mono]
    exact congrArg (Prod.fst ∘ Prod.snd) (e.property l)

/-- Relabelling transports a boundary occurrence by the ambient leg or edge equivalence. -/
@[simp]
theorem Iso.subgraph_legEquiv_source [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) (l : g.SubgraphLeg attach S.val) :
    ((f.subgraph S).legEquiv l).source = Sum.map f.legEquiv f.edgeEquiv l.source :=
  congrArg Prod.fst ((f.subgraphLegEquiv S).property l)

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
  let i : E(K) ↪ E(G) :=
    ⟨Set.inclusion hK.edgeSet_mono, Set.inclusion_injective hK.edgeSet_mono⟩
  have hi : univ.map i = univ.filter (fun e : E(G) => (e : β) ∈ E(K)) :=
    EpsilonEridani.Finset.map_univ_inclusion hK.edgeSet_mono
  rw [← hi, Finset.map_val, Multiset.bind_map]
  apply Multiset.bind_congr
  intro e _
  dsimp only [i, Function.Embedding.coeFn_mk]
  rw [← g.subgraph_endFields_map attach hK e, EpsilonEridani.Sym2.toMultiset_map,
    Multiset.filter_map, Multiset.map_map]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    (Set.inclusion_injective hK.vertexSet_mono).eq_iff]

private theorem subgraph_externalFields_at (hK : K ≤ G) (v : V(K)) :
    (((univ : Finset (g.SubgraphLeg attach K)).filter
        fun l => g.subgraphAttach attach K l = v).val.map (g.subgraph attach hK).legField) =
      ((g.subgraphLegLabels attach K).filter
        fun p => p.1 = Set.inclusion hK.vertexSet_mono v).map Prod.snd := by
  have h := congrArg (fun m : Multiset (V(G) × F) =>
    (m.filter fun p => p.1 = Set.inclusion hK.vertexSet_mono v).map Prod.snd)
    (g.subgraphLegLabels_eq_map attach hK)
  simpa only [Multiset.filter_map, Multiset.map_map, Function.comp_def,
    (Set.inclusion_injective hK.vertexSet_mono).eq_iff, Finset.filter_val] using h.symm

/-- At each retained vertex the subgraph sees exactly the original incident fields.
The ends of omitted lines enter its external-leg contribution. -/
@[simp]
theorem incidentFields_subgraph [Fintype E(K)] (hK : K ≤ G) (v : V(K)) :
    (g.subgraph attach hK).incidentFields (g.subgraphAttach attach K) v =
      g.incidentFields attach (Set.inclusion hK.vertexSet_mono v) := by
  classical
  let u := Set.inclusion hK.vertexSet_mono v
  have hFilter : ∀ s : Multiset (V(G) × F),
      ((s.filter fun p => (p.1 : α) ∈ V(K)).filter fun p => p.1 = u) =
        s.filter fun p => p.1 = u := by
    intro s
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr (fun p _ => by
      exact ⟨And.left, fun hp => ⟨hp, hp.symm ▸ v.property⟩⟩)
  let fields := fun e : E(G) => ((g.endFields e).toMultiset.filter
    fun p => p.1 = u).map Prod.snd
  let legs := ((univ.filter fun l => attach l = u).val.map g.legField)
  let edges : Multiset E(G) := univ.val
  let retained := fun e : E(G) => (e : β) ∈ E(K)
  have hBoundary : ((g.subgraphLegLabels attach K).filter
      fun p => p.1 = u).map Prod.snd = (edges.filter fun e => ¬retained e).bind fields + legs := by
    rw [subgraphLegLabels_eq_filter, hFilter]
    simp only [Multiset.filter_add, Multiset.map_add, Multiset.filter_bind, Multiset.map_bind,
      Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val,
      fields, legs, edges, retained]
  rw [incidentFields_def, incidentFields_def, g.subgraph_internalFields attach hK v,
    g.subgraph_externalFields_at attach hK v, hBoundary]
  calc
    (edges.filter retained).bind fields + ((edges.filter fun e => ¬retained e).bind fields + legs)
        = ((edges.filter retained + edges.filter fun e => ¬retained e).bind fields) + legs := by
          rw [Multiset.add_bind, add_assoc]
    _ = edges.bind fields + legs := by rw [Multiset.filter_add_not]

variable {g attach}

/-- Compatibility at retained vertices gives a compatible labelling of the subgraph. -/
theorem isVertexCompatible_subgraph [Fintype E(K)] (hK : K ≤ G)
    (h : ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
      (g.vertexType u).val.fields = g.incidentFields attach u) :
    (g.subgraph attach hK).IsVertexCompatible (g.subgraphAttach attach K) := by
  rw [isVertexCompatible_iff]
  intro v
  simpa only [subgraph_vertexType, incidentFields_subgraph] using h v

/-- A compatible vertex labelling restricts to a compatible labelling of any subgraph. -/
theorem IsVertexCompatible.subgraph [Fintype E(K)] (h : g.IsVertexCompatible attach) (hK : K ≤ G) :
    (g.subgraph attach hK).IsVertexCompatible (g.subgraphAttach attach K) :=
  isVertexCompatible_subgraph hK fun v =>
    (isVertexCompatible_iff ..).mp h (Set.inclusion hK.vertexSet_mono v)

end IncidentFields

variable {g attach}

/-- Retained lines have the same effective propagator powers in the subgraph. -/
theorem HasPropagatorPowers.subgraph [Fintype E(G)] [Fintype L] {d : ℕ} {ν : β → ℝ}
    (h : g.HasPropagatorPowers d ν) (hK : K ≤ G) :
    (g.subgraph attach hK).HasPropagatorPowers d ν := by
  rw [hasPropagatorPowers_iff] at h ⊢
  intro e
  simpa only [← g.subgraph_endFields_map attach hK e, EpsilonEridani.Sym2.toMultiset_map,
    Multiset.map_map,
    Function.comp_def, Prod.map_snd, id_eq] using h (Set.inclusion hK.edgeSet_mono e)

private theorem finite_vertices_of_connected [Finite E(K)] (hc : K.Connected) :
    Finite V(K) := by
  have hEdge : K.toSimpleGraph.edgeSet.Finite := (Set.finite_range K.edgeEnds).subset <| by
    intro s hs
    induction s using Sym2.ind with
    | mk x y =>
      rw [SimpleGraph.mem_edgeSet, K.toSimpleGraph_adj] at hs
      obtain ⟨e, he⟩ := hs.2
      exact ⟨⟨e, he.edge_mem⟩, (K.edgeEnds_eq_iff_isLink _ x y).mpr he⟩
  have hConnected := connected_iff_toSimpleGraph_connected.mp hc
  exact hConnected.preconnected.finite_edgeSet_iff_finite.mp hEdge

/-- A connected, superficially divergent subgraph has external fields allowed by power counting
when the ambient labelling is compatible at its retained vertices and the powers in the degree
satisfy the propagator-power relation on its retained lines. A compatible labelling of the
contraction in the same theory also requires a vertex type in `T.vertices` with these fields. -/
theorem subgraph_externalFields_mem_renormalizationStructures
    [Fintype E(G)] [Fintype L] [DecidableEq V(G)] (hK : K ≤ G)
    (h : ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
      (g.vertexType u).val.fields = g.incidentFields attach u)
    (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : (g.subgraph attach hK).HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
  have : Finite V(K) := finite_vertices_of_connected hc
  let _ := Fintype.ofFinite V(K)
  exact (isVertexCompatible_subgraph hK h).externalFields_mem_renormalizationStructures
    hc d ν hν (by simpa only [finsum_eq_sum_of_fintype] using hω)

/-- A compatible ambient labelling and propagator powers restrict to the power-counting
criterion on a connected, superficially divergent subgraph. -/
theorem IsVertexCompatible.subgraph_externalFields_mem_renormalizationStructures
    [Fintype E(G)] [Fintype L] [DecidableEq V(G)] (h : g.IsVertexCompatible attach)
    (hK : K ≤ G) (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : g.HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ᶠ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
  have : Finite V(K) := finite_vertices_of_connected hc
  let _ := Fintype.ofFinite V(K)
  exact (h.subgraph hK).externalFields_mem_renormalizationStructures hc d ν (hν.subgraph hK)
    (by simpa only [finsum_eq_sum_of_fintype] using hω)

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
