/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
public import EpsilonEridani.Mathematics.Graph.Contract
import EpsilonEridani.Mathematics.Data.Sym.Sym2

/-!
# Labelled subgraph contraction

Contracting a connected subgraph replaces its vertices by a vertex whose fields are the
external legs on the subgraph and the ends of surviving internal lines on the subgraph.
Both ends of a surviving line contribute if it becomes a self-loop. The replacement is
treated as a vertex type with its own derivative count, so it can also represent a
two-point counterterm in a theory with only quartic interaction vertices.

The underlying multigraph is the edge-set contraction `Graph.contract`.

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

/-- The attachment of an original external leg in the contracted graph. -/
def contractAttach (K : Graph α β) : L → V(G.contract E(K)) :=
  vertexMap G E(K) ∘ attach

/-- An external leg attaches to the image of its original attachment vertex. -/
@[simp]
theorem contractAttach_apply (K : Graph α β) (l : L) :
    contractAttach attach K l = vertexMap G E(K) (attach l) := (rfl)

variable [Fintype E(G)] [Fintype L]
variable {S : Finset (VertexType F)}

/-- The labelling of the contraction by a connected subgraph in a theory with vertex types `S`.
The set `S` must contain the original types and the replacement type, whose fields are the
subgraph's boundary fields and whose derivative count is specified. -/
noncomputable def contract (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    GraphLabeling { T with vertices := S } (G.contract E(K)) L := by
  classical
  let residue : VertexType F := ⟨g.boundaryFields attach K, derivatives⟩
  refine
    { vertexType := fun v =>
        let x := Function.surjInv (vertexMap_surjective G E(K)) v
        if v = replacementVertex hK hc then ⟨residue, hr⟩
        else ⟨(g.vertexType x).val, hS (g.vertexType x).property⟩
      endFields := fun e =>
        (g.endFields (edgeEmbedding G E(K) e)).map (Prod.map (vertexMap G E(K)) id)
      endFields_map_fst := ?_
      legField := g.legField }
  intro e
  rw [Sym2.map_map, Prod.map_fst', ← Sym2.map_map, endFields_map_fst]
  induction h : G.edgeEnds (edgeEmbedding G E(K) e) using Sym2.inductionOn with
  | mk x y =>
    rw [Sym2.map_mk, eq_comm, Graph.edgeEnds_eq_iff_isLink]
    simpa only [coe_vertexMap, coe_edgeEmbedding] using
      ((Graph.edgeEnds_eq_iff_isLink G _ _ _).mp h).contract (edgeEmbedding_notMem G E(K) e)

@[simp]
theorem contract_legField (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) (l : L) :
    (g.contract attach hK hc derivatives hS hr).legField l = g.legField l := (rfl)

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

/-- The contraction preserves the label at each end of a surviving line. -/
@[simp]
theorem contract_endFields (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (e : E(G.contract E(K))) :
    (g.contract attach hK hc derivatives hS hr).endFields e =
      (g.endFields (edgeEmbedding G E(K) e)).map (Prod.map (vertexMap G E(K)) id) := (rfl)

/-- The cograph has the same external field multiset as the original graph. -/
@[simp]
theorem externalFields_contract (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    (g.contract attach hK hc derivatives hS hr).externalFields = g.externalFields := by
  simp only [externalFields_def, contract_legField]

/-- Contraction maps the vertices in the multiset of line ends and preserves their field labels. -/
@[simp↓]
theorem contract_endFields_toMultiset (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (e : E(G.contract E(K))) :
    ((g.contract attach hK hc derivatives hS hr).endFields e).toMultiset =
      (g.endFields (edgeEmbedding G E(K) e)).toMultiset.map (Prod.map (vertexMap G E(K)) id) := by
  rw [contract_endFields, sym2_toMultiset_map]

/-- Contraction preserves the propagator-power relation on all surviving internal lines. -/
theorem HasPropagatorPowers.contract {g : GraphLabeling T G L}
    {d : ℕ} {ν : β → ℝ} (h : g.HasPropagatorPowers d ν)
    (attach : L → V(G)) (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) :
    (g.contract attach hK hc derivatives hS hr).HasPropagatorPowers d ν := by
  rw [hasPropagatorPowers_iff]
  intro e
  have he := (hasPropagatorPowers_iff _ _ _).mp h (edgeEmbedding G E(K) e)
  rw [contract_endFields_toMultiset, Multiset.map_map]
  simpa only [coe_edgeEmbedding, Function.comp_apply, Prod.map_snd, id_eq] using he

variable [Fintype E(G.contract E(K))]

open scoped Classical in
private theorem contract_incidentFields (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (v : V(G.contract E(K))) [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach K) v =
      ((univ.filter fun e : E(G) => (e : β) ∉ E(K)).val.bind fun e =>
        ((g.endFields e).toMultiset.filter fun p => vertexMap G E(K) p.1 = v).map Prod.snd) +
      ((univ.filter fun l => vertexMap G E(K) (attach l) = v).val.map g.legField) := by
  classical
  have he : univ.map (edgeEmbedding G E(K)) =
      univ.filter fun e : E(G) => (e : β) ∉ E(K) := by
    ext e
    simpa only [mem_map, mem_univ, true_and, mem_filter, Set.mem_range] using
      mem_range_edgeEmbedding G E(K) e
  rw [incidentFields_def, ← he, map_val, Multiset.bind_map]
  congr 1
  apply congrArg (univ.val.bind)
  funext e
  -- The contraction maps the vertices in each pair and leaves its field labels intact.
  simp only [contract_endFields_toMultiset, Multiset.filter_map, Multiset.map_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

/-- The replacement vertex is incident to exactly the boundary fields of the subgraph. -/
@[simp]
theorem incidentFields_contract_replacementVertex (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach K)
      (replacementVertex hK hc) = g.boundaryFields attach K := by
  classical
  rw [contract_incidentFields]
  simp only [boundaryFields_def, vertexMap_eq_replacementVertex_iff]

/-- At the vertex replacing a connected subgraph, the incident fields are exactly the
boundary fields of that subgraph. -/
@[simp]
theorem incidentFields_contract_of_mem (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ)
    (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (x : V(G)) (hx : (x : α) ∈ V(K)) [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach K)
      (vertexMap G E(K) x) = g.boundaryFields attach K := by
  rw [(vertexMap_eq_replacementVertex_iff hK hc x).mpr hx,
    incidentFields_contract_replacementVertex]

/-- At a vertex outside the subgraph, contraction preserves the full incident field multiset. -/
@[simp]
theorem incidentFields_contract_of_notMem (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S) (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S)
    (x : V(G)) (hx : (x : α) ∉ V(K))
    [DecidableEq V(G)] [DecidableEq V(G.contract E(K))] :
    (g.contract attach hK hc derivatives hS hr).incidentFields (contractAttach attach K)
      (vertexMap G E(K) x) = g.incidentFields attach x := by
  classical
  have hf (y : V(G)) : vertexMap G E(K) y = vertexMap G E(K) x ↔ y = x := by
    simp [vertexMap_edgeSet_eq_iff hK hc, hx]
  rw [contract_incidentFields]
  simp only [incidentFields_def, hf]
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
    (g.contract attach hK hc derivatives hS hr).IsVertexCompatible (contractAttach attach K) := by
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
