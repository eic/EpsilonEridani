/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Basic

/-!
# Inherited labels and power counting for subgraphs

A subgraph inherits the interaction vertices and internal line labels of its ambient graph.
Its external legs are the ambient external legs at retained vertices and the ends of omitted
internal lines at those vertices. An omitted line with both ends retained contributes two
legs, including when those ends carry identical labels.

This construction preserves vertex compatibility and the propagator-power relation. It lets
one test a subgraph for superficial divergence using the field content on its boundary and
the original interaction vertices. This is the subgraph convention used in the coproduct of
Connes and Kreimer, *Commun. Math. Phys.* **210** (2000), §2.
-/

public section

open Graph Set Finset
open scoped BigOperators

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling

variable {F α β L : Type*} {T : TheoryDatum F} {G K : Graph α β}
variable (g : GraphLabeling T G L) (attach : L → V(G))

open Classical in
/-- The subgraph's external legs, recorded with their ambient attachment vertices and field
labels. The multiset keeps separate occurrences even when vertex and field both coincide. -/
noncomputable def subgraphLegLabels [Fintype E(G)] [Fintype L] (K : Graph α β) :
    Multiset (V(G) × F) :=
  (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind
    fun e => (g.endFields e).toMultiset) +
    univ.val.map fun l => (attach l, g.legField l)).filter fun p => (p.1 : α) ∈ V(K)

open Classical in
/-- The attachment and field multiset of the boundary, with one occurrence per retained end. -/
theorem subgraphLegLabels_def [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.subgraphLegLabels attach K =
      (((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind
        fun e => (g.endFields e).toMultiset) +
        univ.val.map fun l => (attach l, g.legField l)).filter fun p => (p.1 : α) ∈ V(K) :=
  (rfl)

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

/-- Positions in an enumeration of the external legs of the subgraph. -/
noncomputable abbrev SubgraphLeg [Fintype E(G)] [Fintype L] (K : Graph α β) :=
  Fin (g.subgraphLegLabels attach K).toList.length

/-- Attachment of a subgraph leg to its retained vertex. -/
noncomputable def subgraphAttach [Fintype E(G)] [Fintype L] (K : Graph α β)
    (l : g.SubgraphLeg attach K) : V(K) :=
  let p := (g.subgraphLegLabels attach K).toList.get l
  ⟨p.1.val, by
    have hp : p ∈ g.subgraphLegLabels attach K :=
      Multiset.mem_toList.mp (List.get_mem ..)
    exact ((g.mem_subgraphLegLabels attach).mp hp).1⟩

private theorem endFields_mem_vertexSet (hK : K ≤ G) (e : E(K)) {p : V(G) × F}
    (hp : p ∈ g.endFields (Set.inclusion hK.edgeSet_mono e)) : (p.1 : α) ∈ V(K) := by
  have hinc : G.Inc e p.1 := by
    apply (G.mem_edgeEnds_iff (Set.inclusion hK.edgeSet_mono e) p.1).mp
    rw [← g.endFields_map_fst]
    exact Sym2.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨z, hz⟩ := hinc
  exact ((hK.isLink_iff e.property).mpr hz).left_mem

/-- The labelling of a subgraph, with the original vertex types and internal endpoint fields. -/
noncomputable def subgraph [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    GraphLabeling T K (g.SubgraphLeg attach K) where
  vertexType v := g.vertexType (Set.inclusion hK.vertexSet_mono v)
  endFields e := (g.endFields (Set.inclusion hK.edgeSet_mono e)).pmap
    (fun p hp => (⟨p.1.val, hp⟩, p.2)) (fun _ => g.endFields_mem_vertexSet hK e)
  endFields_map_fst e := by
    apply Sym2.map.injective (Set.inclusion_injective hK.vertexSet_mono)
    have hp := Sym2.pmap_eq_map (P := fun p => p ∈ g.endFields (Set.inclusion hK.edgeSet_mono e))
      Prod.fst (g.endFields (Set.inclusion hK.edgeSet_mono e)) (fun _ hm => hm)
    rw [Sym2.map_map, Sym2.pmap_map]
    refine hp.trans ?_
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e.property
    have hEnds := (K.edgeEnds_eq_iff_isLink e ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩).mpr hxy
    rw [hEnds, Sym2.map_mk]
    exact (g.endFields_map_fst _).trans ((G.edgeEnds_eq_iff_isLink _
      (Set.inclusion hK.vertexSet_mono ⟨x, hxy.left_mem⟩)
      (Set.inclusion hK.vertexSet_mono ⟨y, hxy.right_mem⟩)).mpr (hxy.mono hK))
  legField l := ((g.subgraphLegLabels attach K).toList.get l).2

@[simp]
theorem subgraph_vertexType [Fintype E(G)] [Fintype L] (hK : K ≤ G) (v : V(K)) :
    (g.subgraph attach hK).vertexType v = g.vertexType (Set.inclusion hK.vertexSet_mono v) := (rfl)

/-- Re-embedding a subgraph line's labelled endpoints recovers the original labelled line. -/
@[simp]
theorem subgraph_endFields_map [Fintype E(G)] [Fintype L] (hK : K ≤ G) (e : E(K)) :
    ((g.subgraph attach hK).endFields e).map
        (Prod.map (Set.inclusion hK.vertexSet_mono) id) =
      g.endFields (Set.inclusion hK.edgeSet_mono e) := by
  rw [subgraph, Sym2.pmap_map]
  exact (Sym2.pmap_eq_map id _ _).trans (congrFun Sym2.map_id _)

/-- The vertex and field at a subgraph leg are the corresponding boundary label. -/
theorem subgraphAttach_legField [Fintype E(G)] [Fintype L] (hK : K ≤ G)
    (l : g.SubgraphLeg attach K) :
    (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
      (g.subgraph attach hK).legField l) = (g.subgraphLegLabels attach K).toList.get l := (rfl)

/-- The enumeration of subgraph legs recovers the boundary multiset, including attachments. -/
theorem subgraphLegLabels_eq_map [Fintype E(G)] [Fintype L] (hK : K ≤ G) :
    g.subgraphLegLabels attach K =
      (univ : Finset (g.SubgraphLeg attach K)).val.map
        (fun l => (Set.inclusion hK.vertexSet_mono (g.subgraphAttach attach K l),
          (g.subgraph attach hK).legField l)) := by
  simp only [subgraphAttach_legField, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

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
  refine Eq.trans ?_ (congrArg Sym2.toMultiset (g.subgraph_endFields_map attach hK e))
  obtain ⟨x, y⟩ := (g.subgraph attach hK).endFields e
  rfl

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
  have hi : univ.map i = univ.filter (fun e : E(G) => (e : β) ∈ E(K)) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨e, rfl⟩
      exact e.property
    · intro he
      exact ⟨⟨e, he⟩, rfl⟩
  rw [← hi, Finset.map_val, Multiset.bind_map]
  apply Multiset.bind_congr
  intro e _
  dsimp only [i, Function.Embedding.coeFn_mk]
  rw [← g.subgraph_endFields_toMultiset_map attach hK e, Multiset.filter_map, Multiset.map_map]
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
  rw [incidentFields_def, incidentFields_def, g.subgraph_internalFields attach hK v,
    g.subgraph_externalFields_at attach hK v, subgraphLegLabels_def]
  have hFilter : ∀ s : Multiset (V(G) × F),
      ((s.filter fun p => (p.1 : α) ∈ V(K)).filter fun p => p.1 = u) =
        s.filter fun p => p.1 = u := by
    intro s
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr (fun p _ => by
      exact ⟨And.left, fun hp => ⟨hp, hp.symm ▸ v.property⟩⟩)
  rw [hFilter, Multiset.filter_add, Multiset.map_add, Multiset.filter_bind, Multiset.map_bind,
    Multiset.filter_map, Multiset.map_map, ← add_assoc, ← Multiset.add_bind]
  simp only [Finset.filter_val, Multiset.filter_add_not]
  rfl

variable {g attach}

/-- A compatible vertex labelling restricts to a compatible labelling of any subgraph. -/
theorem IsVertexCompatible.subgraph [Fintype E(K)] (h : g.IsVertexCompatible attach) (hK : K ≤ G) :
    (g.subgraph attach hK).IsVertexCompatible (g.subgraphAttach attach K) := by
  rw [isVertexCompatible_iff] at h ⊢
  intro v
  simpa only [subgraph_vertexType, incidentFields_subgraph] using
    h (Set.inclusion hK.vertexSet_mono v)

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

/-- A superficially divergent connected subgraph has external fields allowed by power counting.
A vertex-compatible labelling of the contraction in the same theory also requires a vertex
type in `T.vertices` with this external field multiset. -/
theorem IsVertexCompatible.subgraph_externalFields_mem_renormalizationStructures
    [Fintype E(G)] [Fintype V(K)] [Fintype L]
    [DecidableEq V(G)] (h : g.IsVertexCompatible attach)
    (hK : K ≤ G) (hc : K.Connected) {d : ℕ} {ν : β → ℝ} (hν : g.HasPropagatorPowers d ν)
    (hω : 0 ≤ FeynmanIntegrals.superficialDegree d K ν
      (∑ v, ((g.subgraph attach hK).vertexType v).val.derivatives)) :
    (g.subgraphLegLabels attach K).map Prod.snd ∈ T.renormalizationStructures d := by
  classical
  let : Finite E(K) := Finite.of_injective _ (Set.inclusion_injective hK.edgeSet_mono)
  let := Fintype.ofFinite E(K)
  rw [← externalFields_subgraph g attach hK]
  exact (h.subgraph hK).externalFields_mem_renormalizationStructures hc d ν (hν.subgraph hK) hω

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
