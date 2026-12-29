/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Isomorphism
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
import EpsilonEridani.Mathematics.Data.Sym.Sym2
import TauCeti.Data.Fintype.Fiber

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
private theorem map_filter_of_iff {A B : Type*} (f : A → B) (p : A → Prop) (q : B → Prop)
    (hf : ∀ x, p x ↔ q (f x)) (s : Multiset A) :
    (s.filter p).map f = (s.map f).filter q := by
  rw [Multiset.filter_map]
  exact congrArg (Multiset.map f) (Multiset.filter_congr fun x _ => hf x)

open Classical in
/-- The boundary labels consist of retained attachments from omitted lines and ambient legs. -/
theorem subgraphLegLabels_def [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.subgraphLegLabels attach K =
      (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind
        fun e => (g.endFields e).toMultiset) +
        univ.val.map fun l => (attach l, g.legField l)).filter fun p => (p.1 : α) ∈ V(K) := by
  rw [subgraphLegLabels, subgraphLegSources,
    map_filter_of_iff Prod.snd _ (fun p : V(G) × F => (p.1 : α) ∈ V(K)) (fun _ => Iff.rfl)]
  simp [Multiset.map_bind, Multiset.map_map]

/-- A boundary label is a retained end of an omitted line or a retained ambient external leg. -/
@[simp]
theorem mem_subgraphLegLabels [Fintype E(G)] [Fintype L] {p : V(G) × F} :
    p ∈ g.subgraphLegLabels attach K ↔ (p.1 : α) ∈ V(K) ∧
      ((∃ e : E(G), (e : β) ∉ E(K) ∧ p ∈ g.endFields e) ∨
       ∃ l, (attach l, g.legField l) = p) := by
  classical
  simp only [subgraphLegLabels_def, Multiset.mem_filter, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Sym2.mem_toMultiset]
  exact and_comm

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

open Classical in
/-- Attachment of a subgraph leg to its retained vertex. -/
noncomputable def subgraphAttach [Fintype E(G)] [Fintype L] (K : Graph α β)
    (l : g.SubgraphLeg attach K) : V(K) :=
  ⟨l.label.1.val, by
    have hl : l.1 ∈ g.subgraphLegSources attach K :=
      Multiset.coe_mem (m := g.subgraphLegSources attach K) (x := l)
    unfold subgraphLegSources at hl
    exact (Multiset.mem_filter.mp hl).2⟩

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

/-- The vertex and field at a subgraph leg are the corresponding boundary label. -/
theorem subgraphAttach_legField [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) :
    (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
      (g.subgraph attach hK).legField l) = l.label := (rfl)

/-- A retained ambient leg keeps its original attachment and field. -/
theorem subgraphAttach_legField_of_leg [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {a : L} (ha : l.source = Sum.inl a) :
    (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
      (g.subgraph attach hK).legField l) = (attach a, g.legField a) := by
  classical
  have hl : l.1 ∈ g.subgraphLegSources attach K :=
      Multiset.coe_mem (m := g.subgraphLegSources attach K) (x := l)
  unfold subgraphLegSources at hl
  rw [subgraphAttach_legField, SubgraphLeg.label, eq_comm]
  change l.1.1 = Sum.inl a at ha
  simpa [Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map,
    Prod.ext_iff, ha] using (Multiset.mem_filter.mp hl).1

/-- A boundary leg from an internal line records an end of that omitted line. -/
theorem subgraphAttach_legField_of_edge [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) {e : E(G)} (he : l.source = Sum.inr e) :
    (e : β) ∉ E(K) ∧
      (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
        (g.subgraph attach hK).legField l) ∈ g.endFields e := by
  classical
  have hl : l.1 ∈ g.subgraphLegSources attach K :=
      Multiset.coe_mem (m := g.subgraphLegSources attach K) (x := l)
  unfold subgraphLegSources at hl
  change l.1.1 = Sum.inr e at he
  simpa [subgraphAttach_legField, SubgraphLeg.label, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map, Prod.ext_iff, he, eq_comm (b := e)] using (Multiset.mem_filter.mp hl).1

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

private theorem subgraph_endFields_toMultiset_map [Fintype E(G)] [Fintype L]
    (hK : K ≤ G) (e : E(K)) :
    (((g.subgraph attach hK).endFields e).toMultiset.map
        (Prod.map (Set.inclusion hK.vertexSet_mono) id)) =
      (g.endFields (Set.inclusion hK.edgeSet_mono e)).toMultiset := by
  rw [← sym2_toMultiset_map, g.subgraph_endFields_map]

open Classical in
private theorem map_univ_edgeInclusion [Fintype E(G)] [Fintype E(K)] (hK : K ≤ G) :
    (univ : Finset E(K)).map ⟨Set.inclusion hK.edgeSet_mono, Set.inclusion_injective _⟩ =
      univ.filter (fun e : E(G) => (e : β) ∈ E(K)) := by
  rw [Finset.map_eq_image, ← Finset.univ_filter_mem_range]
  simp only [Function.Embedding.coeFn_mk, Set.range_inclusion, Set.mem_ofPred_eq]

section RestrictionIsomorphisms

open Classical in
private noncomputable def legEquivOfLabels {A B C : Type*} [Fintype A] [Fintype B]
    {a : A → C} {b : B → C} (h : univ.val.map a = univ.val.map b) :
    {e : A ≃ B // ∀ l, b (e l) = a l} :=
  let hEquiv := Function.exists_equiv_of_map_univ_eq h
  ⟨hEquiv.choose, congrFun hEquiv.choose_spec⟩

/-- Restricting to the full graph preserves the labelled graph. -/
noncomputable def subgraphSelfIso [Fintype E(G)] [Fintype L] :
    Iso (g.subgraph attach (le_refl G)) (g.subgraphAttach attach G) g attach := by
  classical
  have hLabels : g.subgraphLegLabels attach G = univ.val.map
      (fun l => (attach l, g.legField l)) := by
    simp [subgraphLegLabels_def]
  let e := legEquivOfLabels ((g.subgraphLegLabels_eq_map attach (le_refl G)).symm.trans hLabels)
  refine ⟨Graph.Iso.refl G, e.val, fun _ => by simp, ?_, ?_, ?_⟩
  · intro a
    simp only [Graph.Iso.refl_edgeEquiv, Graph.Iso.refl_vertexEquiv, Equiv.refl_apply,
      Sym2.equivCongr_apply]
    have hMap : Prod.map (Set.inclusion (le_refl G).vertexSet_mono) (@id F) =
        (Equiv.refl V(G)).prodCongr (Equiv.refl F) := by
      funext p
      rfl
    rw [← hMap, g.subgraph_endFields_map]
  · exact fun l => congrArg Prod.snd (e.property l)
  · intro l
    simpa using congrArg Prod.fst (e.property l)

open Classical in
private theorem subgraphLegLabels_nested [Fintype E(G)] [Fintype L] [Fintype E(K)]
    {J : Graph α β} (hK : K ≤ G) (hJ : J ≤ K) :
    ((g.subgraph attach hK).subgraphLegLabels (g.subgraphAttach attach K) J).map
        (Prod.map (Set.inclusion hK.vertexSet_mono) id) =
      g.subgraphLegLabels attach J := by
  let i : E(K) ↪ E(G) := ⟨Set.inclusion hK.edgeSet_mono, Set.inclusion_injective _⟩
  let p := fun x : V(G) × F => (x.1 : α) ∈ V(J)
  have hi : univ.map i = univ.filter (fun e : E(G) => (e : β) ∈ E(K)) :=
    map_univ_edgeInclusion hK
  have hImage : (univ.filter fun e : E(K) => (e : β) ∉ E(J)).map i =
      univ.filter (fun e : E(G) => (e : β) ∈ E(K) ∧ (e : β) ∉ E(J)) := by
    change (univ.filter ((fun e : E(G) => (e : β) ∉ E(J)) ∘ i)).map i = _
    rw [← Finset.filter_map, hi]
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
  rw [subgraphLegLabels_def, map_filter_of_iff (Prod.map (Set.inclusion hK.vertexSet_mono) id)
    (fun x : V(K) × F => (x.1 : α) ∈ V(J)) p (fun _ => Iff.rfl),
    Multiset.map_add, Multiset.map_bind, Multiset.map_map]
  simp_rw [g.subgraph_endFields_toMultiset_map attach hK]
  simp only [Function.comp_def, Prod.map_apply', id_eq]
  rw [← g.subgraphLegLabels_eq_map attach hK]
  have hEnds := congrArg (fun s : Finset E(G) => s.val.bind
    fun e => (g.endFields e).toMultiset) hImage
  simp only [Finset.map_val, Multiset.bind_map, i,
    Function.Embedding.coeFn_mk] at hEnds
  rw [hEnds]
  rw [subgraphLegLabels_def, subgraphLegLabels_def]
  have hFilter (m : Multiset (V(G) × F)) :
      (m.filter fun x => (x.1 : α) ∈ V(K)).filter p = m.filter p := by
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun _ _ => ⟨And.left, fun hx => ⟨hx, hJ.vertexSet_mono hx⟩⟩
  rw [Multiset.filter_add, hFilter, ← Multiset.filter_add, ← add_assoc,
    ← Multiset.add_bind, hPartition]

/-- Restricting first to an intermediate subgraph and then to a smaller one gives the same
labelled graph up to isomorphism as restricting directly to the smaller subgraph. -/
noncomputable def subgraphSubgraphIso [Fintype E(G)] [Fintype L] {J : Graph α β}
    (hK : K ≤ G) (hJ : J ≤ K) :
    let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
    Iso ((g.subgraph attach hK).subgraph (g.subgraphAttach attach K) hJ)
      ((g.subgraph attach hK).subgraphAttach (g.subgraphAttach attach K) J)
      (g.subgraph attach (hJ.trans hK)) (g.subgraphAttach attach J) := by
  classical
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let a := fun l =>
    (Set.inclusion (hJ.trans hK).vertexSet_mono
      ((g.subgraph attach hK).subgraphAttach (g.subgraphAttach attach K) J l),
      ((g.subgraph attach hK).subgraph (g.subgraphAttach attach K) hJ).legField l)
  let b := fun l => (Set.inclusion (hJ.trans hK).vertexSet_mono (g.subgraphAttach attach J l),
    (g.subgraph attach (hJ.trans hK)).legField l)
  have hLabels : univ.val.map a = univ.val.map b := by
    rw [← g.subgraphLegLabels_eq_map attach (hJ.trans hK),
      ← g.subgraphLegLabels_nested attach hK hJ,
      (g.subgraph attach hK).subgraphLegLabels_eq_map _ hJ, Multiset.map_map]
    rfl
  let e := legEquivOfLabels hLabels
  refine ⟨Graph.Iso.refl J, e.val, fun _ => by simp, ?_, ?_, ?_⟩
  · intro edge
    have hRefl : ⇑((Equiv.refl V(J)).prodCongr (Equiv.refl F)) = id := by
      funext p
      rfl
    simp only [Graph.Iso.refl_edgeEquiv, Graph.Iso.refl_vertexEquiv, Equiv.refl_apply,
      Sym2.equivCongr_apply, hRefl]
    rw [congrFun Sym2.map_id, id_eq]
    apply Sym2.map.injective
      (Function.Injective.prodMap (Set.inclusion_injective (hJ.trans hK).vertexSet_mono)
        (@Function.injective_id F))
    rw [g.subgraph_endFields_map]
    rw [show (Prod.map (Set.inclusion (hJ.trans hK).vertexSet_mono) id :
      V(J) × F → V(G) × F) =
        Prod.map (Set.inclusion hK.vertexSet_mono) id ∘
          Prod.map (Set.inclusion hJ.vertexSet_mono) id from rfl,
      ← Sym2.map_map, subgraph_endFields_map, subgraph_endFields_map]
  · exact fun l => congrArg Prod.snd (e.property l)
  · intro l
    rw [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
    exact Set.inclusion_injective (hJ.trans hK).vertexSet_mono
      (congrArg Prod.fst (e.property l))

variable {α' β' L' : Type*} {H : Graph α' β'} {g attach}
  {h : GraphLabeling T H L'} {attach' : L' → V(H)}

open Classical in
private theorem Iso.subgraphLegLabels_map [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    (g.subgraphLegLabels attach S.val).map (f.vertexEquiv.prodCongr (Equiv.refl F)) =
      h.subgraphLegLabels attach' (f.toIso.mapSubgraph S) := by
  have hEdges :
      (univ.filter fun e : E(G) => (e : β) ∉ E(S.val)).map f.edgeEquiv.toEmbedding =
        univ.filter (fun e : E(H) => (e : β') ∉ E(f.toIso.mapSubgraph S)) := by
    rw [← Finset.map_univ_equiv f.edgeEquiv, Finset.filter_map]
    simp
  rw [subgraphLegLabels_def, subgraphLegLabels_def, map_filter_of_iff _ _
    (fun p : V(H) × F => (p.1 : α') ∈ V(f.toIso.mapSubgraph S)) (fun p => by simp)]
  congr 1
  rw [Multiset.map_add, ← hEdges, Finset.map_val, Multiset.bind_map, Multiset.map_bind,
    ← Multiset.map_univ_val_equiv f.legEquiv, Multiset.map_map, Multiset.map_map]
  congr 1
  · exact Multiset.bind_congr fun edge _ => (f.endFields_toMultiset_eq edge).symm
  · exact Multiset.map_congr rfl fun l _ => by simp [f.attach_eq]

/-- Restriction to a subgraph is preserved by relabelling the ambient graph. -/
noncomputable def Iso.subgraph [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L']
    (f : Iso g attach h attach') (S : Set.Iic G) :
    Iso (g.subgraph attach S.property) (g.subgraphAttach attach S.val)
      (h.subgraph attach' (f.toIso.mapSubgraph_le S))
      (h.subgraphAttach attach' (f.toIso.mapSubgraph S)) := by
  classical
  let a := fun l => (f.vertexEquiv (Set.inclusion S.property.vertexSet_mono
      (g.subgraphAttach attach S.val l)), (g.subgraph attach S.property).legField l)
  let b := fun l => (Set.inclusion (f.toIso.mapSubgraph_le S).vertexSet_mono
    (h.subgraphAttach attach' (f.toIso.mapSubgraph S) l),
    (h.subgraph attach' (f.toIso.mapSubgraph_le S)).legField l)
  have hLabels : univ.val.map a = univ.val.map b := by
    rw [← h.subgraphLegLabels_eq_map attach', ← f.subgraphLegLabels_map S,
      g.subgraphLegLabels_eq_map attach S.property, Multiset.map_map]
    rfl
  let e := legEquivOfLabels hLabels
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
  · exact fun l => congrArg Prod.snd (e.property l)
  · intro l
    apply Set.inclusion_injective (f.toIso.mapSubgraph_le S).vertexSet_mono
    rw [hv]
    exact congrArg Prod.fst (e.property l)

end RestrictionIsomorphisms

section IncidentFields

variable [Fintype E(G)] [Fintype L]
variable [DecidableEq V(G)]

open Classical in
private theorem subgraph_internalFields [Fintype E(K)] [DecidableEq V(K)] (hK : K ≤ G) (v : V(K)) :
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
    map_univ_edgeInclusion hK
  rw [← hi, Finset.map_val, Multiset.bind_map]
  apply Multiset.bind_congr
  intro e _
  dsimp only [i, Function.Embedding.coeFn_mk]
  rw [← g.subgraph_endFields_toMultiset_map attach hK e, Multiset.filter_map, Multiset.map_map]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    (Set.inclusion_injective hK.vertexSet_mono).eq_iff]

private theorem subgraph_externalFields_at [DecidableEq V(K)] (hK : K ≤ G) (v : V(K)) :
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
theorem incidentFields_subgraph (hK : K ≤ G) (v : V(K)) :
    let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
    let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
    (g.subgraph attach hK).incidentFields (g.subgraphAttach attach K) v =
      g.incidentFields attach (Set.inclusion hK.vertexSet_mono v) := by
  classical
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
  dsimp only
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
    rw [subgraphLegLabels_def, hFilter]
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
theorem isVertexCompatible_subgraph (hK : K ≤ G)
    (h : ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
      (g.vertexType u).val.fields = g.incidentFields attach u) :
    let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
    let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
    (g.subgraph attach hK).IsVertexCompatible (g.subgraphAttach attach K) := by
  rw [isVertexCompatible_iff]
  intro v
  simpa only [subgraph_vertexType, incidentFields_subgraph] using h v

/-- A compatible vertex labelling restricts to a compatible labelling of any subgraph. -/
theorem IsVertexCompatible.subgraph (h : g.IsVertexCompatible attach) (hK : K ≤ G) :
    let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
    let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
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
  simpa only [← g.subgraph_endFields_toMultiset_map attach hK e, Multiset.map_map,
    Function.comp_def, Prod.map_snd, id_eq] using h (Set.inclusion hK.edgeSet_mono e)

/-- A connected, superficially divergent subgraph has external fields allowed by power counting
when the ambient labelling is compatible at its retained vertices and the powers in the degree
satisfy the propagator-power relation on its retained lines. A compatible labelling of the
contraction in the same theory also requires a vertex type in `T.vertices` with these fields. -/
theorem subgraph_externalFields_mem_renormalizationStructures
    [Fintype E(G)] [Fintype V(K)] [Fintype L] [DecidableEq V(G)] (hK : K ≤ G)
    (h : ∀ v : V(K), let u := Set.inclusion hK.vertexSet_mono v
      (g.vertexType u).val.fields = g.incidentFields attach u)
    (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : (g.subgraph attach hK).HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d := by
  let _ : Fintype E(K) := Fintype.ofInjective _ (Set.inclusion_injective hK.edgeSet_mono)
  let _ : DecidableEq V(K) := (Set.inclusion_injective hK.vertexSet_mono).decidableEq
  exact (isVertexCompatible_subgraph hK h).externalFields_mem_renormalizationStructures
    hc d ν hν hω

/-- A compatible ambient labelling and propagator powers restrict to the power-counting
criterion on a connected, superficially divergent subgraph. -/
theorem IsVertexCompatible.subgraph_externalFields_mem_renormalizationStructures
    [Fintype E(G)] [Fintype V(K)] [Fintype L] [DecidableEq V(G)] (h : g.IsVertexCompatible attach)
    (hK : K ≤ G) (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : g.HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraph attach hK).externalFields ∈ T.renormalizationStructures d :=
  GraphLabeling.subgraph_externalFields_mem_renormalizationStructures hK
    (fun v => (isVertexCompatible_iff ..).mp h (Set.inclusion hK.vertexSet_mono v))
    hc (hν.subgraph hK) hω

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
