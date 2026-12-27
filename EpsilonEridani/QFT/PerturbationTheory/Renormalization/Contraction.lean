/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
public import EpsilonEridani.Mathematics.Graph.Contract
public import EpsilonEridani.Mathematics.Data.Sym.Sym2

/-!
# Labelled subgraph contraction

Contracting a connected subgraph replaces its vertices by a vertex whose fields are the
external legs on the subgraph and the ends of surviving internal lines on the subgraph.
Both ends of a surviving line contribute if it becomes a self-loop. The replacement is
treated as a vertex type with its own derivative count, so it can also represent a
two-point counterterm in a theory with only quartic interaction vertices.

For any edge set, the labelling of `Graph.contract` retains the fields on surviving lines and
external legs. The incident fields at a contracted vertex come from line ends and leg attachments
in its vertex fibre.

## Reference

* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2.
-/

public section

open Finset
open scoped Graph Sym2

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling

variable {F α β L : Type*} {T : TheoryDatum F} {G K : Graph α β}
variable (g : GraphLabeling T G L) (attach : L → V(G))

open EpsilonEridani.GraphContraction

/-- The external fields of an embedded subgraph, counted with their multiplicities.
An internal line of the ambient graph contributes one occurrence per end on the subgraph
if the line is absent from the subgraph. -/
noncomputable def boundaryFields [Fintype E(G)] [Fintype L] (K : Graph α β) : Multiset F := by
  classical
  exact ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind fun e =>
    ((g.endFields e).toMultiset.filter fun p => (p.1 : α) ∈ V(K)).map Prod.snd) +
    ((univ.filter fun l => (attach l : α) ∈ V(K)).val.map g.legField)

open scoped Classical in
/-- The boundary fields come from the surviving internal lines and the original external legs. -/
theorem boundaryFields_def [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.boundaryFields attach K =
      ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind fun e =>
        ((g.endFields e).toMultiset.filter fun p => (p.1 : α) ∈ V(K)).map Prod.snd) +
      ((univ.filter fun l => (attach l : α) ∈ V(K)).val.map g.legField) := (rfl)

/-- A boundary field labels a surviving internal-line end on the subgraph or an external leg
attached to it. -/
@[simp]
theorem mem_boundaryFields [Fintype E(G)] [Fintype L] (K : Graph α β) {f : F} :
    f ∈ g.boundaryFields attach K ↔
      (∃ e : E(G), (e : β) ∉ E(K) ∧ ∃ v : V(G), (v : α) ∈ V(K) ∧ (v, f) ∈ g.endFields e) ∨
      (∃ l, (attach l : α) ∈ V(K) ∧ g.legField l = f) := by
  classical
  simp [boundaryFields_def, Multiset.mem_bind, Multiset.mem_map, Prod.exists, and_comm]

/-- The boundary fields of the whole graph are its external fields. -/
@[simp]
theorem boundaryFields_self [Fintype E(G)] [Fintype L] :
    g.boundaryFields attach G = g.externalFields := by
  classical
  simp [boundaryFields_def, externalFields_def, Subtype.coe_prop]

/-- The attachment of an original external leg after contracting an edge set. -/
def contractAttach (I : Set β) : L → V(G.contract I) :=
  vertexMap G I ∘ attach

/-- An external leg attaches to the image of its original attachment vertex. -/
@[simp]
theorem contractAttach_apply (I : Set β) (l : L) :
    contractAttach attach I l = vertexMap G I (attach l) := (rfl)

variable {S : Finset (VertexType F)}

/-- Label the contraction of an edge set with prescribed vertex types. The fields on external
legs and at the ends of surviving internal lines are inherited from the original labelling. -/
def contractEdges (I : Set β) (types : V(G.contract I) → ↥S) :
    GraphLabeling { T with vertices := S } (G.contract I) L where
  vertexType := types
  endFields e := (g.endFields (edgeEmbedding G I e)).map
    (Prod.map (vertexMap G I) id)
  endFields_map_fst e := by
    rw [Sym2.map_map, Prod.map_fst', ← Sym2.map_map, endFields_map_fst, edgeEnds_contract]
  legField := g.legField

/-- The vertex types of the contraction are given by the prescribed assignment. -/
@[simp]
theorem contractEdges_vertexType (I : Set β) (types : V(G.contract I) → ↥S)
    (v : V(G.contract I)) : (g.contractEdges I types).vertexType v = types v := (rfl)

/-- The contraction preserves the label at each end of a surviving line. -/
@[simp]
theorem contractEdges_endFields (I : Set β) (types : V(G.contract I) → ↥S)
    (e : E(G.contract I)) :
    (g.contractEdges I types).endFields e =
      (g.endFields (edgeEmbedding G I e)).map (Prod.map (vertexMap G I) id) := (rfl)

/-- The contraction preserves the label of each external leg. -/
@[simp]
theorem contractEdges_legField (I : Set β) (types : V(G.contract I) → ↥S) (l : L) :
    (g.contractEdges I types).legField l = g.legField l := (rfl)

/-- The cograph has the same external field multiset as the original graph. -/
@[simp]
theorem externalFields_contractEdges [Fintype L] (I : Set β) (types : V(G.contract I) → ↥S) :
    (g.contractEdges I types).externalFields = g.externalFields := by
  simp only [externalFields_def, contractEdges_legField]

/-- Contraction preserves the propagator-power relation on all surviving internal lines. -/
theorem HasPropagatorPowers.contractEdges {g : GraphLabeling T G L}
    {d : ℕ} {ν : β → ℝ} (h : g.HasPropagatorPowers d ν)
    (I : Set β) (types : V(G.contract I) → ↥S) :
    (g.contractEdges I types).HasPropagatorPowers d ν := by
  rw [hasPropagatorPowers_iff]
  intro e
  have he := (hasPropagatorPowers_iff _ _ _).mp h (edgeEmbedding G I e)
  rw [contractEdges_endFields, sym2_toMultiset_map, Multiset.map_map]
  simpa only [coe_edgeEmbedding, Function.comp_apply, Prod.map_snd, id_eq] using he

variable [Fintype E(G)] [Fintype L]

open scoped Classical in
/-- The fields on surviving line ends and external legs whose original vertices map to `v`.
Every end in the fibre contributes separately, including both ends of a resulting self-loop. -/
noncomputable def contractedIncidentFields (I : Set β) (v : V(G.contract I))
    [DecidableEq V(G.contract I)] : Multiset F :=
  ((univ.filter fun e : E(G) => (e : β) ∉ I).val.bind fun e =>
    ((g.endFields e).toMultiset.filter fun p => vertexMap G I p.1 = v).map Prod.snd) +
  ((univ.filter fun l => vertexMap G I (attach l) = v).val.map g.legField)

open scoped Classical in
/-- The fibre formula counts surviving line ends and original external legs separately. -/
theorem contractedIncidentFields_def (I : Set β) (v : V(G.contract I))
    [DecidableEq V(G.contract I)] :
    g.contractedIncidentFields attach I v =
      ((univ.filter fun e : E(G) => (e : β) ∉ I).val.bind fun e =>
        ((g.endFields e).toMultiset.filter fun p => vertexMap G I p.1 = v).map Prod.snd) +
      ((univ.filter fun l => vertexMap G I (attach l) = v).val.map g.legField) := (rfl)

/-- After contraction the incident fields are the surviving fields from the original vertex
fibre. -/
theorem incidentFields_contractEdges (I : Set β) (types : V(G.contract I) → ↥S)
    [Fintype E(G.contract I)] (v : V(G.contract I)) [DecidableEq V(G.contract I)] :
    (g.contractEdges I types).incidentFields (contractAttach attach I) v =
      g.contractedIncidentFields attach I v := by
  classical
  have he : univ.map (edgeEmbedding G I) =
      univ.filter fun e : E(G) => (e : β) ∉ I := by
    ext e
    simpa only [mem_map, mem_univ, true_and, mem_filter, Set.mem_range] using
      mem_range_edgeEmbedding G I e
  rw [incidentFields_def, contractedIncidentFields_def, ← he, map_val, Multiset.bind_map]
  simp only [contractEdges_endFields, sym2_toMultiset_map, Multiset.filter_map,
    Multiset.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    contractAttach_apply, contractEdges_legField]

/-- The prescribed vertex types are compatible precisely when their fields agree with the
surviving fields from each original vertex fibre. -/
theorem isVertexCompatible_contractEdges_iff (I : Set β) (types : V(G.contract I) → ↥S)
    [Fintype E(G.contract I)] [DecidableEq V(G.contract I)] :
    (g.contractEdges I types).IsVertexCompatible (contractAttach attach I) ↔
      ∀ v, (types v).val.fields = g.contractedIncidentFields attach I v := by
  simp only [isVertexCompatible_iff, contractEdges_vertexType, incidentFields_contractEdges]

/-- The labelling of the contraction by a connected subgraph in a theory with vertex types `S`.
The set `S` must contain the original types and the replacement type, whose fields are the
subgraph's boundary fields and whose derivative count is specified. -/
noncomputable def contract (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    GraphLabeling { T with vertices := S } (G.contract E(K)) L := by
  classical
  exact g.contractEdges E(K) fun v =>
    if v = replacementVertex hK hc then ⟨⟨g.boundaryFields attach K, derivatives⟩, hr⟩
    else
      let x := Function.surjInv (vertexMap_surjective G E(K)) v
      ⟨(g.vertexType x).val, hS (g.vertexType x).property⟩

/-- Contracting a connected subgraph preserves the labels on surviving line ends. -/
@[simp]
theorem contract_endFields (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (e : E(G.contract E(K))) :
    (g.contract attach hK hc derivatives hS hr).endFields e =
      (g.endFields (edgeEmbedding G E(K) e)).map (Prod.map (vertexMap G E(K)) id) := (rfl)

/-- Contracting a connected subgraph preserves the label of each external leg. -/
@[simp]
theorem contract_legField (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) (l : L) :
    (g.contract attach hK hc derivatives hS hr).legField l = g.legField l := (rfl)

/-- Contracting a connected subgraph preserves the external field multiset. -/
@[simp]
theorem externalFields_contract (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    (g.contract attach hK hc derivatives hS hr).externalFields = g.externalFields := by
  rw [contract, externalFields_contractEdges]

/-- Contracting a connected subgraph preserves the propagator-power relation. -/
theorem HasPropagatorPowers.contract {g : GraphLabeling T G L}
    {d : ℕ} {ν : β → ℝ} (h : g.HasPropagatorPowers d ν)
    (attach : L → V(G)) (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    (g.contract attach hK hc derivatives hS hr).HasPropagatorPowers d ν := by
  rw [GraphLabeling.contract]
  exact h.contractEdges _ _

/-- The replacement vertex has the boundary fields and the specified derivative count. -/
@[simp]
theorem contract_vertexType_replacementVertex_val (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    ((g.contract attach hK hc derivatives hS hr).vertexType (replacementVertex hK hc)).val =
      ⟨g.boundaryFields attach K, derivatives⟩ := by
  simp [contract]

open scoped Classical in
/-- At each original vertex, contraction takes the replacement type on the subgraph and
the original type elsewhere. -/
@[simp]
theorem contract_vertexType_val (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) (x : V(G)) :
    ((g.contract attach hK hc derivatives hS hr).vertexType (vertexMap G E(K) x)).val =
      if (x : α) ∈ V(K) then ⟨g.boundaryFields attach K, derivatives⟩
      else (g.vertexType x).val := by
  classical
  let y := Function.surjInv (vertexMap_surjective G E(K)) (vertexMap G E(K) x)
  have hy : vertexMap G E(K) y = vertexMap G E(K) x :=
    Function.rightInverse_surjInv (vertexMap_surjective G E(K)) _
  by_cases hx : (x : α) ∈ V(K)
  · rw [ite_eq_left hx, (vertexMap_eq_replacementVertex_iff hK hc x).mpr hx,
      contract_vertexType_replacementVertex_val]
  · have hyx : Function.surjInv (vertexMap_surjective G E(K)) (vertexMap G E(K) x) = x :=
      ((vertexMap_edgeSet_eq_iff hK hc y x).mp hy).resolve_right (fun h => hx h.2)
    simp [contract, hx, hyx]

variable [Fintype E(G.contract E(K))]

/-- The replacement vertex is incident to exactly the boundary fields of the subgraph. -/
@[simp]
theorem incidentFields_contract_replacementVertex (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach E(K))
      (replacementVertex hK hc) = g.boundaryFields attach K := by
  classical
  rw [contract, incidentFields_contractEdges]
  simp only [contractedIncidentFields_def, boundaryFields_def, vertexMap_eq_replacementVertex_iff]

/-- At the vertex replacing a connected subgraph, the incident fields are exactly the
boundary fields of that subgraph. -/
@[simp]
theorem incidentFields_contract_of_mem (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (x : V(G)) (hx : (x : α) ∈ V(K)) [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach E(K))
      (vertexMap G E(K) x) = g.boundaryFields attach K := by
  rw [(vertexMap_eq_replacementVertex_iff hK hc x).mpr hx,
    incidentFields_contract_replacementVertex]

/-- At a vertex outside the subgraph, contraction preserves the full incident field multiset. -/
@[simp]
theorem incidentFields_contract_of_notMem (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (x : V(G)) (hx : (x : α) ∉ V(K))
    [DecidableEq V(G)] [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach E(K))
      (vertexMap G E(K) x) = g.incidentFields attach x := by
  classical
  have hf (y : V(G)) : vertexMap G E(K) y = vertexMap G E(K) x ↔ y = x := by
    simp [vertexMap_edgeSet_eq_iff hK hc, hx]
  rw [contract, incidentFields_contractEdges]
  simp only [contractedIncidentFields_def, incidentFields_def, hf]
  congr 1
  rw [Finset.filter_val, Multiset.bind_filter]
  apply Multiset.bind_congr
  intro e _
  split_ifs with he
  · symm
    rw [Multiset.filter_eq_nil.mpr, Multiset.map_zero]
    intro p hp hpx
    have hmem : p.1 ∈ G.edgeEnds e := by
      rw [← g.endFields_map_fst]
      exact Sym2.mem_map.mpr ⟨p, Sym2.mem_toMultiset.mp hp, rfl⟩
    obtain ⟨y, hxy⟩ := (Graph.mem_edgeEnds_iff G e p.1).mp hmem
    exact hx (hpx ▸ ((hK.isLink_iff he).mpr hxy).left_mem)
  · rfl

/-- Contraction preserves vertex compatibility in any target theory whose vertex types
include the original types and the replacement type. -/
theorem IsVertexCompatible.contract {g : GraphLabeling T G L} {attach : L → V(G)}
    [DecidableEq V(G)] (h : g.IsVertexCompatible attach)
    (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).IsVertexCompatible
      (contractAttach attach E(K)) := by
  classical
  rw [isVertexCompatible_iff]
  intro v
  obtain ⟨x, rfl⟩ := vertexMap_surjective G E(K) v
  rw [contract_vertexType_val g attach hK hc]
  by_cases hx : (x : α) ∈ V(K)
  · simpa only [ite_eq_left hx] using
      (incidentFields_contract_of_mem g attach hK hc derivatives hS hr x hx).symm
  · rw [ite_eq_right hx, incidentFields_contract_of_notMem g attach hK hc derivatives hS hr x hx]
    exact ((isVertexCompatible_iff _ _).mp h) x

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
