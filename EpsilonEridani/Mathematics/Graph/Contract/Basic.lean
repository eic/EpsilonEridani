/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Combinatorics.Graph.Maps
public import EpsilonEridani.Mathematics.Graph.Component
public import EpsilonEridani.Mathematics.Graph.Delete
public import EpsilonEridani.Mathematics.Graph.Subgraph
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
public import TauCeti.Combinatorics.Graph.EdgeEnds
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Edge contraction in multigraphs

Contracting a set of edges identifies vertices in each connected component of the spanning
restriction to those edges, and removes the contracted edges. Uncontracted edges retain their
identities, including parallel edges and edges that become self-loops. Reachability in the
contraction along a set `F`, restricted to edges in `I`, corresponds to reachability using
edges in `I ∪ F` in the original graph.

We use `Graph.map` and `Graph.deleteEdges` and the reachability and connected component API
from TauCeti (`Graph.Reachable`, `Graph.connectedComponentOf`). The ambient quotient keeps
points outside the vertex set as singleton classes, so the construction also handles the empty
graph without choosing a vertex. The actual vertex set is the image of the original vertex set.
The maps on actual vertices and surviving edges are `Graph.contractVertexMap` and
`Graph.contractEdgeEmbedding`.
Their action on endpoints is given by `Graph.edgeEnds_contract`.
Contracting a connected subgraph replaces its vertices by the single vertex
`Graph.contractReplacementVertex`, and `Graph.prod_contract_mul_prod_subgraph` compares products
over the vertices of the graph and of the contraction. `Graph.sum_contract_add_sum_subgraph` is the
version for sums.

The quotient map, descent of vertex functions and preservation of connectedness parallel the
Serre-graph collapse formalization in `TauCeti.Combinatorics.Graph.Serre.Collapse`.

Contraction is transitive: contracting `F₁` and then `F₂` is the contraction by `F₁ ∪ F₂`, up to
the canonical relabelling `Graph.contractContractEquiv` of the two vertex quotients
(`Graph.map_contractContractEquiv`), and hence isomorphic to it as a multigraph with the same edges
(`Graph.contractContractIso`). In particular contractions of two edge sets commute
(`Graph.contractCommIso`). These are the identities by which contracting nested or disjoint
subgraphs of a Feynman graph one after another agrees with contracting them together.
The bridges of a contraction are the bridges of the original graph outside the contracted set
(`Graph.isBridge_contract_iff`).
The construction also commutes with graph isomorphisms (`Graph.Iso.contractIso`),
and up to isomorphism it depends only on the edges of the graph in the contracted set
(`Graph.contractIsoOfInterEq`).
It uses TauCeti's `Graph.Iso.subgraphIso` on the spanning restrictions and edge deletions,
and `Graph.Iso.connectedComponentEquiv` on the components of the restrictions.
-/

public section

open Set

variable {α β : Type*} {G : Graph α β} {F : Set β} {x y : α} {e : β}

namespace Graph

/-- The map to the vertex quotient for contraction of `F`. -/
def contractVertex (G : Graph α β) (F : Set β) : α → Quot (G.restrict F).Reachable :=
  Quot.mk _

/-- Every element of the ambient vertex quotient has a representative in `α`. -/
theorem contractVertex_surjective (G : Graph α β) (F : Set β) :
    Function.Surjective (G.contractVertex F) := Quot.mk_surjective

/-- The vertex quotient identifies reachable pairs, with singleton classes outside the graph. -/
theorem contractVertex_eq_iff :
    G.contractVertex F x = G.contractVertex F y ↔ x = y ∨ (G.restrict F).Reachable x y :=
  ⟨fun h => eqvGen_reachable_iff.mp (Quot.eqvGen_exact h),
    fun h => Quot.eqvGen_sound (eqvGen_reachable_iff.mpr h)⟩

/-- Two original vertices have the same contracted vertex exactly when they are reachable
using edges in `F`. -/
@[simp]
theorem contractVertex_eq_iff_of_mem (hx : x ∈ V(G)) :
    G.contractVertex F x = G.contractVertex F y ↔ (G.restrict F).Reachable x y := by
  rw [contractVertex_eq_iff]
  exact or_iff_right_of_imp fun h => h ▸ Reachable.refl (by simpa using hx)

/-- Edge contraction in a multigraph. Vertices are identified along paths in the spanning
restriction to `F`, and edges in `F` are deleted. -/
def contract (G : Graph α β) (F : Set β) : Graph (Quot (G.restrict F).Reachable) β :=
  (G.map (G.contractVertex F)).deleteEdges F

/-- The vertex set is the image of the original vertices under the quotient map. -/
@[simp, grind =]
theorem vertexSet_contract (G : Graph α β) (F : Set β) :
    V(G.contract F) = G.contractVertex F '' V(G) := by
  simp [contract]

/-- The edge set consists of the original edges outside the contracted set. -/
@[simp, grind =]
theorem edgeSet_contract (G : Graph α β) (F : Set β) :
    E(G.contract F) = E(G) \ F := by
  simp [contract]

instance [Finite V(G)] : Finite V(G.contract F) := by
  rw [vertexSet_contract]
  exact ((Set.toFinite V(G)).image _).to_subtype

instance [Finite E(G)] : Finite E(G.contract F) := by
  rw [edgeSet_contract]
  exact (Set.toFinite E(G)).sdiff.to_subtype

/-- The vertex map lands in the vertex set of the contraction exactly on original vertices. -/
@[simp↓, grind =]
theorem contractVertex_mem_vertexSet_iff : G.contractVertex F x ∈ V(G.contract F) ↔ x ∈ V(G) := by
  rw [vertexSet_contract]
  constructor
  · rintro ⟨y, hy, heq⟩
    exact ((contractVertex_eq_iff_of_mem hy).mp heq).right_mem
  · exact Set.mem_image_of_mem _

/-- The links of a contraction are exactly the surviving links with their endpoints identified. -/
@[simp, grind =]
theorem contract_isLink_iff {u v : Quot (G.restrict F).Reachable} :
    (G.contract F).IsLink e u v ↔
      e ∉ F ∧ ∃ a b, G.IsLink e a b ∧ G.contractVertex F a = u ∧ G.contractVertex F b = v := by
  simp [contract, Relation.map_apply, eq_comm, and_comm]

/-- The original endpoints of a contracted edge are identified. -/
theorem IsLink.contractVertex_eq (h : G.IsLink e x y) (he : e ∈ F) :
    G.contractVertex F x = G.contractVertex F y := by
  have hrestrict : (G.restrict F).IsLink e x y := ⟨he, h⟩
  exact (contractVertex_eq_iff_of_mem h.left_mem).mpr hrestrict.reachable

/-- An edge outside the contracted set remains a link between the images of its endpoints. -/
theorem IsLink.contract (h : G.IsLink e x y) (he : e ∉ F) :
    (G.contract F).IsLink e (G.contractVertex F x) (G.contractVertex F y) :=
  contract_isLink_iff.mpr ⟨he, x, y, h, rfl, rfl⟩

/-- A vertex function identifying the two endpoints of every contracted edge descends to the
vertex quotient. -/
def contractLift {δ : Sort*} (G : Graph α β) (F : Set β) (f : α → δ)
    (hf : ∀ ⦃e a b⦄, e ∈ F → G.IsLink e a b → f a = f b) :
    Quot (G.restrict F).Reachable → δ :=
  Quot.lift f fun _ _ h => h.elim fun p =>
    p.eq_of_forall_isLink f fun _ _ _ he => hf he.1 he.2

/-- The descended function agrees with the original function on the vertex representatives. -/
@[simp]
theorem contractLift_contractVertex {δ : Sort*} (f : α → δ)
    (hf : ∀ ⦃e a b⦄, e ∈ F → G.IsLink e a b → f a = f b) :
    G.contractLift F f hf (G.contractVertex F x) = f x := (rfl)

/-- The descended function is unique. -/
theorem contractLift_unique {δ : Sort*} (f : α → δ)
    (hf : ∀ ⦃e a b⦄, e ∈ F → G.IsLink e a b → f a = f b)
    {g : Quot (G.restrict F).Reachable → δ} (hg : g ∘ G.contractVertex F = f) :
    g = G.contractLift F f hf := by
  apply (G.contractVertex_surjective F).injective_comp_right
  exact hg.trans (by
    funext x
    simp only [Function.comp_apply, contractLift_contractVertex])

/-- Reachability using edges in `I` after contracting `F` is precisely reachability using
edges in `I ∪ F` in the original graph. -/
@[simp]
theorem reachable_contract_restrict_iff (I : Set β) :
    ((G.contract F).restrict I).Reachable (G.contractVertex F x) (G.contractVertex F y) ↔
      (G.restrict (I ∪ F)).Reachable x y := by
  constructor
  · intro h
    -- Descend the connected-class map for the larger restriction to the contracted vertices.
    let f := G.contractLift F (Quot.mk (G.restrict (I ∪ F)).Reachable)
      (fun _ _ _ he hab => Quot.sound (hab.reachable_restrict (mem_union_right I he)))
    have heq : f (G.contractVertex F x) = f (G.contractVertex F y) := h.elim fun p =>
      p.eq_of_forall_isLink f (by
        intro e u v he
        rw [restrict_isLink] at he
        obtain ⟨heI, he⟩ := he
        obtain ⟨_, a, b, hab, rfl, rfl⟩ := contract_isLink_iff.mp he
        simpa only [f, contractLift_contractVertex] using
          Quot.sound (hab.reachable_restrict (mem_union_left F heI)))
    have hxy : Quot.mk (G.restrict (I ∪ F)).Reachable x =
        Quot.mk (G.restrict (I ∪ F)).Reachable y := by
      simpa only [f, contractLift_contractVertex] using heq
    rcases eqvGen_reachable_iff.mp (Quot.eqvGen_exact hxy) with rfl | hr
    · apply Reachable.refl
      rw [vertexSet_restrict, ← contractVertex_mem_vertexSet_iff (G := G) (F := F)]
      simpa only [vertexSet_restrict] using h.left_mem
    · exact hr
  · intro h
    obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
    clear h
    induction p with
    | nil =>
      apply Reachable.refl
      rw [vertexSet_restrict, contractVertex_mem_vertexSet_iff]
      simpa only [vertexSet_restrict] using hx
    | cons e hlink p ih =>
      have hp := ih hlink.right_mem
      rw [restrict_isLink] at hlink
      obtain ⟨he, hab⟩ := hlink
      by_cases heF : e ∈ F
      · rwa [hab.contractVertex_eq heF]
      · have hstep := hab.contract heF
        exact (hstep.reachable_restrict (he.resolve_right heF)).trans hp

/-- Contraction neither separates nor joins connected components of the original graph. -/
@[simp]
theorem reachable_contract_iff :
    (G.contract F).Reachable (G.contractVertex F x) (G.contractVertex F y) ↔ G.Reachable x y := by
  have h := reachable_contract_restrict_iff (G := G) (F := F) (x := x) (y := y) univ
  rwa [Set.univ_union, (restrict_eq_self_iff _ _).mpr (subset_univ _),
    (restrict_eq_self_iff _ _).mpr (subset_univ _)] at h

/-- Reachability after contracting `F` and deleting `I` is precisely reachability after deleting
the edges of `I` outside `F` from the original graph. -/
@[simp]
theorem reachable_contract_deleteEdges_iff (I : Set β) :
    ((G.contract F).deleteEdges I).Reachable (G.contractVertex F x) (G.contractVertex F y) ↔
      (G.deleteEdges (I \ F)).Reachable x y := by
  rw [← restrict_compl, ← restrict_compl, reachable_contract_restrict_iff, sdiff_eq, compl_inter,
    compl_compl]

/-- Reachability is preserved by contracting any edge set. -/
theorem Reachable.contract (h : G.Reachable x y) (F : Set β) :
    (G.contract F).Reachable (G.contractVertex F x) (G.contractVertex F y) :=
  reachable_contract_iff.mpr h

/-- Contraction preserves and reflects connectedness, including for the empty graph. -/
@[simp]
theorem connected_contract_iff : (G.contract F).Connected ↔ G.Connected := by
  simp only [connected_iff_forall_reachable, vertexSet_contract]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne.of_image, fun _ _ hx hy => (reachable_contract_iff (F := F)).mp ?_⟩
    exact h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
  · rintro ⟨hne, h⟩
    refine ⟨hne.image _, ?_⟩
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact (h hx hy).contract F

/-- The bridges of a contraction are the bridges of the original graph outside the contracted
set. -/
@[simp]
theorem isBridge_contract_iff : (G.contract F).IsBridge e ↔ e ∉ F ∧ G.IsBridge e := by
  by_cases he : e ∈ E(G) \ F
  · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he.1
    rw [(IsLink.contract hxy he.2).isBridge_iff_not_reachable_deleteEdges,
      hxy.isBridge_iff_not_reachable_deleteEdges, reachable_contract_deleteEdges_iff,
      sdiff_eq_left.mpr (disjoint_singleton_left.mpr he.2)]
    exact (and_iff_right he.2).symm
  · refine ⟨fun h => (he (G.edgeSet_contract F ▸ h.mem_edgeSet)).elim,
      fun h => (he ⟨h.2.mem_edgeSet, h.1⟩).elim⟩

/-- The vertex map of a contraction restricted to actual vertices. -/
def contractVertexMap (G : Graph α β) (F : Set β) (x : V(G)) : V(G.contract F) :=
  ⟨G.contractVertex F x, Graph.contractVertex_mem_vertexSet_iff.mpr x.property⟩

@[simp]
theorem coe_contractVertexMap (G : Graph α β) (F : Set β) (x : V(G)) :
    (contractVertexMap G F x).val = G.contractVertex F x := (rfl)

/-- Every actual vertex of the contraction comes from an actual vertex of the original graph. -/
theorem contractVertexMap_surjective (G : Graph α β) (F : Set β) :
    Function.Surjective (contractVertexMap G F) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, hx, rfl⟩ := Graph.vertexSet_contract G F ▸ hq
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Two actual vertices have the same image exactly when they are reachable using edges in `F`. -/
@[simp]
theorem contractVertexMap_eq_iff (G : Graph α β) (F : Set β) (x y : V(G)) :
    contractVertexMap G F x = contractVertexMap G F y ↔ (G.restrict F).Reachable x y :=
  Subtype.ext_iff.trans (Graph.contractVertex_eq_iff_of_mem x.property)

/-- Contracting a connected subgraph identifies precisely its vertices with one another
and leaves every other vertex in a singleton fibre. -/
theorem contractVertexMap_edgeSet_eq_iff {K : Graph α β} (hK : K ≤ G) (hc : K.Connected)
    (x y : V(G)) :
    contractVertexMap G E(K) x = contractVertexMap G E(K) y ↔
      x = y ∨ ((x : α) ∈ V(K) ∧ (y : α) ∈ V(K)) := by
  classical
  let f : α → Option α := fun v => if v ∈ V(K) then none else some v
  have hf : ∀ ⦃e a b⦄, e ∈ E(K) → G.IsLink e a b → f a = f b := by
    intro e a b he hab
    have h := (hK.isLink_iff he).mpr hab
    simp [f, h.left_mem, h.right_mem]
  constructor
  · intro h
    have h' : f x = f y := by
      simpa only [coe_contractVertexMap, Graph.contractLift_contractVertex] using
        congrArg (G.contractLift E(K) f hf) (congrArg Subtype.val h)
    by_cases hx : (x : α) ∈ V(K) <;> by_cases hy : (y : α) ∈ V(K) <;>
      simp_all [f, Subtype.ext_iff]
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (contractVertexMap_eq_iff G E(K) x y).mpr
        ((hc.reachable hx hy).mono (Graph.le_restrict_edgeSet hK))

/-- The vertex replacing a connected subgraph in the contraction by its edge set. -/
noncomputable def contractReplacementVertex {K : Graph α β} (hK : K ≤ G) (hc : K.Connected) :
    V(G.contract E(K)) :=
  contractVertexMap G E(K) ⟨hc.nonempty.some, hK.vertexSet_mono hc.nonempty.some_mem⟩

/-- The vertices mapping to the replacement vertex are precisely those in the subgraph. -/
@[simp]
theorem contractVertexMap_eq_contractReplacementVertex_iff {K : Graph α β}
    (hK : K ≤ G) (hc : K.Connected) (x : V(G)) :
    contractVertexMap G E(K) x = contractReplacementVertex hK hc ↔ (x : α) ∈ V(K) := by
  rw [contractReplacementVertex, contractVertexMap_edgeSet_eq_iff hK hc]
  exact ⟨fun h => h.elim (fun h => h ▸ hc.nonempty.some_mem) And.left,
    fun hx => .inr ⟨hx, hc.nonempty.some_mem⟩⟩

/-- Contracting a connected subgraph trades the vertices of the subgraph for the replacement
vertex. A function `h` on the vertices of the contraction that agrees with `f` at every vertex
outside the subgraph therefore has the product of `f`, with the factors of the subgraph exchanged
for the value of `h` at the replacement vertex. -/
@[to_additive /-- Contracting a connected subgraph trades the vertices of the subgraph for the
replacement vertex. A function `h` on the vertices of the contraction that agrees with `f` at every
vertex outside the subgraph therefore has the sum of `f`, with the terms of the subgraph exchanged
for the value of `h` at the replacement vertex. -/]
theorem prod_contract_mul_prod_subgraph {K : Graph α β} (hK : K ≤ G) (hc : K.Connected)
    {M : Type*} [CommMonoid M] [Fintype V(G)] [Fintype V(K)] [Fintype V(G.contract E(K))]
    {f : V(G) → M} {h : V(G.contract E(K)) → M}
    (hf : ∀ x : V(G), (x : α) ∉ V(K) → h (contractVertexMap G E(K) x) = f x) :
    (∏ v, h v) * ∏ v : V(K), f (Set.inclusion hK.vertexSet_mono v) =
      h (contractReplacementVertex hK hc) * ∏ v, f v := by
  classical
  have hin : ∏ v : V(K), f (Set.inclusion hK.vertexSet_mono v) =
      ∏ x ∈ Finset.univ.filter fun x : V(G) => (x : α) ∈ V(K), f x :=
    Finset.prod_bij (fun v _ => Set.inclusion hK.vertexSet_mono v) (by simp)
      (fun _ _ _ _ hvw => Set.inclusion_injective _ hvw)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hout : ∏ x ∈ Finset.univ.filter fun x : V(G) => (x : α) ∉ V(K), f x =
      ∏ v ∈ {contractReplacementVertex hK hc}ᶜ, h v := by
    refine Finset.prod_bij (fun x _ => contractVertexMap G E(K) x) (by simp) ?_ ?_ ?_
    · intro x hx y _ hxy
      exact ((contractVertexMap_edgeSet_eq_iff hK hc x y).mp hxy).resolve_right
        fun hxy => (Finset.mem_filter.mp hx).2 hxy.1
    · intro v hv
      obtain ⟨x, rfl⟩ := contractVertexMap_surjective G E(K) v
      exact ⟨x, by simpa using hv, rfl⟩
    · exact fun x hx => (hf x (Finset.mem_filter.mp hx).2).symm
  rw [Fintype.prod_eq_mul_prod_compl (contractReplacementVertex hK hc), hin, ← hout, mul_assoc,
    mul_comm (Finset.prod (Finset.univ.filter fun x : V(G) => (x : α) ∉ V(K)) f),
    Finset.prod_filter_mul_prod_filter_not]

/-- The embedding of the surviving edges into the original edge set. -/
def contractEdgeEmbedding (G : Graph α β) (F : Set β) : E(G.contract F) ↪ E(G) :=
  Set.embeddingOfSubset _ _ (by rw [Graph.edgeSet_contract]; exact Set.sdiff_subset)

@[simp]
theorem coe_contractEdgeEmbedding (G : Graph α β) (F : Set β) (e : E(G.contract F)) :
    (contractEdgeEmbedding G F e).val = e.val :=
  Set.embeddingOfSubset_apply_coe _ _ _ _

/-- A surviving edge is outside the contracted set. -/
@[simp↓]
theorem contractEdgeEmbedding_notMem (G : Graph α β) (F : Set β) (e : E(G.contract F)) :
    (contractEdgeEmbedding G F e).val ∉ F := by
  rw [coe_contractEdgeEmbedding]
  have he : e.val ∈ E(G) \ F := by simpa only [← Graph.edgeSet_contract] using e.property
  exact he.2

/-- The surviving-edge embedding has as its range exactly the edges outside the contracted set. -/
@[simp↓]
theorem mem_range_contractEdgeEmbedding (G : Graph α β) (F : Set β) (e : E(G)) :
    e ∈ Set.range (contractEdgeEmbedding G F) ↔ e.val ∉ F := by
  constructor
  · rintro ⟨e', rfl⟩
    exact contractEdgeEmbedding_notMem G F e'
  · intro he
    refine ⟨⟨e, ?_⟩, Subtype.ext (coe_contractEdgeEmbedding G F _)⟩
    rw [Graph.edgeSet_contract]
    exact ⟨e.property, he⟩

/-- The ends of a surviving edge are the images of its original ends under contraction. -/
@[simp]
theorem edgeEnds_contract (G : Graph α β) (F : Set β) (e : E(G.contract F)) :
    (G.contract F).edgeEnds e = (G.edgeEnds (contractEdgeEmbedding G F e)).map
      (contractVertexMap G F) := by
  induction h : G.edgeEnds (contractEdgeEmbedding G F e) using Sym2.inductionOn with
  | mk x y =>
    rw [Sym2.map_mk, Graph.edgeEnds_eq_iff_isLink]
    simpa only [coe_contractVertexMap, coe_contractEdgeEmbedding] using
      ((Graph.edgeEnds_eq_iff_isLink G _ _ _).mp h).contract
        (contractEdgeEmbedding_notMem G F e)

private def contractVertexOn (G : Graph α β) (F : Set β) :
    V(G.restrict F) → V(G.contract F) := fun x =>
  contractVertexMap G F ⟨x, by simpa using x.property⟩

private theorem contractVertexOn_eq_iff (G : Graph α β) (F : Set β)
    (x y : V(G.restrict F)) :
    contractVertexOn G F x = contractVertexOn G F y ↔ (G.restrict F).Reachable x y :=
  contractVertexMap_eq_iff G F ⟨x, by simpa using x.property⟩ ⟨y, by simpa using y.property⟩

private theorem contractVertexOn_surjective (G : Graph α β) (F : Set β) :
    Function.Surjective (contractVertexOn G F) := by
  intro q
  obtain ⟨x, rfl⟩ := contractVertexMap_surjective G F q
  exact ⟨⟨x, by simp⟩, rfl⟩

/-- The vertices of a contraction are in bijection with the connected components of the
spanning restriction to the contracted edges. -/
noncomputable def contractVertexEquiv (G : Graph α β) (F : Set β) :
    (G.restrict F).ConnectedComponent ≃ V(G.contract F) :=
  ConnectedComponent.equivOfSurjective (contractVertexOn G F) (contractVertexOn_eq_iff G F)
    (contractVertexOn_surjective G F)

/-- In particular, contraction leaves one vertex for each component of the spanning
restriction, including isolated vertices. -/
@[simp↓]
theorem ncard_vertexSet_contract (G : Graph α β) (F : Set β) :
    V(G.contract F).ncard = (G.restrict F).componentCount := by
  rw [← Nat.card_coe_set_eq, componentCount_def]
  exact Nat.card_congr (G.contractVertexEquiv F).symm

/-- The bijection on contracted vertices sends the component containing `x` to the class of `x`. -/
@[simp]
theorem contractVertexEquiv_connectedComponentOf (hx : x ∈ V(G.restrict F)) :
    ↑(G.contractVertexEquiv F ((G.restrict F).connectedComponentOf x hx)) =
      G.contractVertex F x := by
  rw [contractVertexEquiv, ConnectedComponent.equivOfSurjective_connectedComponentOf]
  simp only [contractVertexOn, coe_contractVertexMap]

private noncomputable def contractComponentOn (G : Graph α β) (F : Set β) :
    V(G) → (G.contract F).ConnectedComponent := fun x =>
  (G.contract F).connectedComponentOf (G.contractVertex F x)
    (contractVertex_mem_vertexSet_iff.mpr x.property)

private theorem contractComponentOn_eq_iff (G : Graph α β) (F : Set β) (x y : V(G)) :
    contractComponentOn G F x = contractComponentOn G F y ↔ G.Reachable x y :=
  (connectedComponentOf_eq_connectedComponentOf_iff _ _).trans reachable_contract_iff

private theorem contractComponentOn_surjective (G : Graph α β) (F : Set β) :
    Function.Surjective (contractComponentOn G F) := by
  intro C
  obtain ⟨q, hq⟩ := C.property.nonempty
  obtain ⟨x, hx, rfl⟩ := vertexSet_contract G F ▸ C.property.le.vertexSet_mono hq
  exact ⟨⟨x, hx⟩, (C.eq_connectedComponentOf hq).symm⟩

/-- Contraction induces a bijection on connected components. -/
noncomputable def contractConnectedComponentEquiv (G : Graph α β) (F : Set β) :
    G.ConnectedComponent ≃ (G.contract F).ConnectedComponent :=
  ConnectedComponent.equivOfSurjective (contractComponentOn G F) (contractComponentOn_eq_iff G F)
    (contractComponentOn_surjective G F)

/-- The component bijection sends the component of a vertex to the component of its image. -/
@[simp]
theorem contractConnectedComponentEquiv_connectedComponentOf (hx : x ∈ V(G)) :
    G.contractConnectedComponentEquiv F (G.connectedComponentOf x hx) =
      (G.contract F).connectedComponentOf (G.contractVertex F x)
        (contractVertex_mem_vertexSet_iff.mpr hx) := by
  rw [contractConnectedComponentEquiv, ConnectedComponent.equivOfSurjective_connectedComponentOf]
  simp only [contractComponentOn]

/-- Edge contraction leaves the number of connected components unchanged. -/
@[simp]
theorem componentCount_contract (G : Graph α β) (F : Set β) :
    (G.contract F).componentCount = G.componentCount := by
  simp only [componentCount_def]
  exact Nat.card_congr (G.contractConnectedComponentEquiv F).symm

/-- Contracting an edge with distinct endpoints decreases the number of vertices by one. -/
theorem IsLink.ncard_vertexSet_contract_singleton_add_one [Finite V(G)]
    (h : G.IsLink e x y) (hne : x ≠ y) :
    V(G.contract {e}).ncard + 1 = V(G).ncard := by
  -- Use TauCeti's bridge results `Graph.IsLink.isBridge_iff_not_reachable_deleteEdges` and
  -- `Graph.IsBridge.componentCount_deleteEdges` on the spanning restriction to that edge.
  let H := G.restrict {e}
  have hlink : H.IsLink e x y := ⟨mem_singleton e, h⟩
  have hempty : E(H.deleteEdges {e}) = ∅ := by
    simp only [H, edgeSet_deleteEdges, edgeSet_restrict]
    exact sdiff_eq_empty.mpr inter_subset_right
  have hbridge : H.IsBridge e := hlink.isBridge_iff_not_reachable_deleteEdges.mpr
    fun hr => hne (hr.eq_of_edgeSet_eq_empty hempty)
  have hc := hbridge.componentCount_deleteEdges
  rw [componentCount_eq_ncard_vertexSet_of_edgeSet_eq_empty hempty] at hc
  rw [ncard_vertexSet_contract]
  simpa [H] using hc.symm

section ContractContract

variable {F₁ F₂ : Set β}

/-- Contracting `F₁` and then `F₂` identifies the same vertices as contracting `F` at once, when
`F₁ ∪ F₂ = F`: this is the relabelling between the two vertex quotients. The set `F` is kept
separate from `F₁ ∪ F₂` so that, for instance, contracting the edges of a subgraph `γ ≤ δ` and then
those of `δ` is compared with contracting the edges of `δ` directly. -/
def contractContractEquiv (G : Graph α β) (h : F₁ ∪ F₂ = F) :
    Quot ((G.contract F₁).restrict F₂).Reachable ≃ Quot (G.restrict F).Reachable where
  toFun := (G.contract F₁).contractLift F₂
    (G.contractLift F₁ (G.contractVertex F) fun _ _ _ he hab =>
      hab.contractVertex_eq (h.subset (mem_union_left F₂ he)))
    fun _ _ _ he huv => by
      obtain ⟨-, a, b, hab, rfl, rfl⟩ := contract_isLink_iff.mp huv
      exact hab.contractVertex_eq (h.subset (mem_union_right F₁ he))
  invFun := G.contractLift F (fun x => (G.contract F₁).contractVertex F₂ (G.contractVertex F₁ x))
    fun e _ _ he hab => by
      by_cases he₁ : e ∈ F₁
      · rw [hab.contractVertex_eq he₁]
      · exact (hab.contract he₁).contractVertex_eq
          (((mem_union _ _ _).mp (h.symm.subset he)).resolve_left he₁)
  left_inv q := by
    obtain ⟨u, rfl⟩ := (G.contract F₁).contractVertex_surjective F₂ q
    obtain ⟨x, rfl⟩ := G.contractVertex_surjective F₁ u
    simp only [contractLift_contractVertex]
  right_inv q := by
    obtain ⟨x, rfl⟩ := G.contractVertex_surjective F q
    simp only [contractLift_contractVertex]

/-- The relabelling sends the class of `x` after two contractions to its class after one. -/
@[simp]
theorem contractContractEquiv_contractVertex (h : F₁ ∪ F₂ = F) (x : α) :
    G.contractContractEquiv h ((G.contract F₁).contractVertex F₂ (G.contractVertex F₁ x)) =
      G.contractVertex F x := (rfl)

/-- The inverse relabelling sends the class of `x` after one contraction to its class after
two. -/
@[simp]
theorem contractContractEquiv_symm_contractVertex (h : F₁ ∪ F₂ = F) (x : α) :
    (G.contractContractEquiv h).symm (G.contractVertex F x) =
      (G.contract F₁).contractVertex F₂ (G.contractVertex F₁ x) := (rfl)

/-- Two original vertices have the same class after contracting `F₁` and then `F₂` exactly when
they have the same class after contracting `F = F₁ ∪ F₂`. -/
theorem contractVertex_contractVertex_eq_iff (h : F₁ ∪ F₂ = F) {x y : α} :
    (G.contract F₁).contractVertex F₂ (G.contractVertex F₁ x) =
        (G.contract F₁).contractVertex F₂ (G.contractVertex F₁ y) ↔
      G.contractVertex F x = G.contractVertex F y := by
  rw [← (G.contractContractEquiv h).injective.eq_iff, contractContractEquiv_contractVertex,
    contractContractEquiv_contractVertex]

/-- A class is a vertex of the once-contracted graph exactly when its preimage under the
relabelling is a vertex of the twice-contracted graph. -/
-- `simp↓`: the subterm lemma `vertexSet_contract` would otherwise rewrite `V(G.contract F)` first.
@[simp↓, grind =]
theorem contractContractEquiv_mem_vertexSet_iff (h : F₁ ∪ F₂ = F)
    {u : Quot ((G.contract F₁).restrict F₂).Reachable} :
    G.contractContractEquiv h u ∈ V(G.contract F) ↔ u ∈ V((G.contract F₁).contract F₂) := by
  obtain ⟨u, rfl⟩ := (G.contract F₁).contractVertex_surjective F₂ u
  obtain ⟨x, rfl⟩ := G.contractVertex_surjective F₁ u
  simp only [contractContractEquiv_contractVertex, contractVertex_mem_vertexSet_iff]

/-- The relabelling matches the links of the twice-contracted graph with those of the
once-contracted graph. -/
-- `simp↓`: `contract_isLink_iff` would otherwise unfold the left-hand side first.
@[simp↓, grind =]
theorem contract_isLink_contractContractEquiv_iff (h : F₁ ∪ F₂ = F)
    {u v : Quot ((G.contract F₁).restrict F₂).Reachable} :
    (G.contract F).IsLink e (G.contractContractEquiv h u) (G.contractContractEquiv h v) ↔
      ((G.contract F₁).contract F₂).IsLink e u v := by
  obtain ⟨u, rfl⟩ := (G.contract F₁).contractVertex_surjective F₂ u
  obtain ⟨x, rfl⟩ := G.contractVertex_surjective F₁ u
  obtain ⟨v, rfl⟩ := (G.contract F₁).contractVertex_surjective F₂ v
  obtain ⟨y, rfl⟩ := G.contractVertex_surjective F₁ v
  have hF : e ∉ F ↔ e ∉ F₁ ∧ e ∉ F₂ := by rw [← h, mem_union, not_or]
  simp only [contractContractEquiv_contractVertex, contract_isLink_iff, hF]
  constructor
  · rintro ⟨⟨he₁, he₂⟩, a, b, hab, hx, hy⟩
    exact ⟨he₂, _, _, ⟨he₁, a, b, hab, rfl, rfl⟩, (contractVertex_contractVertex_eq_iff h).mpr hx,
      (contractVertex_contractVertex_eq_iff h).mpr hy⟩
  · rintro ⟨he₂, _, _, ⟨he₁, a, b, hab, rfl, rfl⟩, hx, hy⟩
    exact ⟨⟨he₁, he₂⟩, a, b, hab, (contractVertex_contractVertex_eq_iff h).mp hx,
      (contractVertex_contractVertex_eq_iff h).mp hy⟩

/-- **Contraction is transitive**: contracting `F₁` and then `F₂` gives the contraction by
`F = F₁ ∪ F₂`, after relabelling the vertices by `Graph.contractContractEquiv`. -/
theorem map_contractContractEquiv (h : F₁ ∪ F₂ = F) :
    ((G.contract F₁).contract F₂).map (G.contractContractEquiv h) = G.contract F := by
  have hφ := (G.contractContractEquiv h).injective
  refine Graph.ext (Set.ext fun q => ?_) fun e x y => ?_
  · obtain ⟨u, rfl⟩ := (G.contractContractEquiv h).surjective q
    rw [vertexSet_map, hφ.mem_set_image, contractContractEquiv_mem_vertexSet_iff]
  · obtain ⟨u, rfl⟩ := (G.contractContractEquiv h).surjective x
    obtain ⟨v, rfl⟩ := (G.contractContractEquiv h).surjective y
    rw [map_isLink, Relation.map_apply_apply hφ hφ, contract_isLink_contractContractEquiv_iff]

/-- **Contraction is transitive**, as an isomorphism of multigraphs: contracting `F₁` and then
`F₂` is isomorphic to contracting `F₁ ∪ F₂ = F`, by `Graph.contractContractEquiv` on vertices and
the identity on edges. For subgraphs `γ ≤ δ`, taking `F₁ = E(γ)` and `F₂ = F = E(δ)` compares
contracting `γ` and then the remaining edges of `δ` with contracting `δ` at once. -/
def contractContractIso (G : Graph α β) (h : F₁ ∪ F₂ = F) :
    Iso ((G.contract F₁).contract F₂) (G.contract F) where
  vertexEquiv := (G.contractContractEquiv h).subtypeEquiv fun _ =>
    (contractContractEquiv_mem_vertexSet_iff h).symm
  edgeEquiv := Equiv.subtypeEquivRight fun _ => by simp [← h, sdiff_sdiff]
  map_isLink_iff _ _ _ := contract_isLink_contractContractEquiv_iff h

/-- The vertex bijection of `Graph.contractContractIso` is the relabelling of classes. -/
@[simp]
theorem coe_contractContractIso_vertexEquiv (h : F₁ ∪ F₂ = F)
    (u : V((G.contract F₁).contract F₂)) :
    ((G.contractContractIso h).vertexEquiv u : Quot (G.restrict F).Reachable) =
      G.contractContractEquiv h u := (rfl)

/-- The edge bijection of `Graph.contractContractIso` keeps every edge. -/
@[simp]
theorem coe_contractContractIso_edgeEquiv (h : F₁ ∪ F₂ = F)
    (e : E((G.contract F₁).contract F₂)) :
    ((G.contractContractIso h).edgeEquiv e : β) = e := (rfl)

/-- The inverse vertex bijection of `Graph.contractContractIso` is the inverse relabelling. -/
@[simp]
theorem coe_contractContractIso_vertexEquiv_symm (h : F₁ ∪ F₂ = F) (u : V(G.contract F)) :
    ((G.contractContractIso h).vertexEquiv.symm u :
        Quot ((G.contract F₁).restrict F₂).Reachable) =
      (G.contractContractEquiv h).symm u := (rfl)

/-- The inverse edge bijection of `Graph.contractContractIso` keeps every edge. -/
@[simp]
theorem coe_contractContractIso_edgeEquiv_symm (h : F₁ ∪ F₂ = F) (e : E(G.contract F)) :
    ((G.contractContractIso h).edgeEquiv.symm e : β) = e := (rfl)

/-- Contractions of two edge sets commute up to isomorphism of multigraphs, the identity on
edges. -/
def contractCommIso (G : Graph α β) (F₁ F₂ : Set β) :
    Iso ((G.contract F₁).contract F₂) ((G.contract F₂).contract F₁) :=
  (G.contractContractIso rfl).trans (G.contractContractIso (union_comm F₂ F₁)).symm

/-- The vertex bijection of `Graph.contractCommIso` passes through the classes of
`G.contract (F₁ ∪ F₂)`. -/
@[simp]
theorem coe_contractCommIso_vertexEquiv (u : V((G.contract F₁).contract F₂)) :
    ((G.contractCommIso F₁ F₂).vertexEquiv u : Quot ((G.contract F₂).restrict F₁).Reachable) =
      (G.contractContractEquiv (union_comm F₂ F₁)).symm (G.contractContractEquiv rfl u) := by
  simp [contractCommIso, Iso.trans_vertexEquiv, Iso.symm_vertexEquiv]

/-- The edge bijection of `Graph.contractCommIso` keeps every edge. -/
@[simp]
theorem coe_contractCommIso_edgeEquiv (e : E((G.contract F₁).contract F₂)) :
    ((G.contractCommIso F₁ F₂).edgeEquiv e : β) = e := by
  simp [contractCommIso, Iso.trans_edgeEquiv, Iso.symm_edgeEquiv]

/-- Commuting the contractions back is the inverse isomorphism. -/
@[simp]
theorem contractCommIso_symm : (G.contractCommIso F₁ F₂).symm = G.contractCommIso F₂ F₁ := by
  refine Iso.ext (Equiv.ext fun u => ?_) (Equiv.ext fun e => ?_)
  · rw [Iso.symm_vertexEquiv, Equiv.symm_apply_eq]
    obtain ⟨u, hu⟩ := u
    obtain ⟨u, rfl⟩ := (G.contract F₂).contractVertex_surjective F₁ u
    obtain ⟨x, rfl⟩ := G.contractVertex_surjective F₂ u
    ext
    simp
  · rw [Iso.symm_edgeEquiv, Equiv.symm_apply_eq]
    ext
    simp

/-- The inverse vertex bijection of `Graph.contractCommIso` passes through the classes of
`G.contract (F₂ ∪ F₁)`. -/
@[simp]
theorem coe_contractCommIso_vertexEquiv_symm (u : V((G.contract F₂).contract F₁)) :
    ((G.contractCommIso F₁ F₂).vertexEquiv.symm u :
        Quot ((G.contract F₁).restrict F₂).Reachable) =
      (G.contractContractEquiv (union_comm F₁ F₂)).symm (G.contractContractEquiv rfl u) := by
  rw [← Iso.symm_vertexEquiv, contractCommIso_symm, coe_contractCommIso_vertexEquiv]

/-- The inverse edge bijection of `Graph.contractCommIso` keeps every edge. -/
@[simp]
theorem coe_contractCommIso_edgeEquiv_symm (e : E((G.contract F₂).contract F₁)) :
    ((G.contractCommIso F₁ F₂).edgeEquiv.symm e : β) = e := by
  rw [← Iso.symm_edgeEquiv, contractCommIso_symm, coe_contractCommIso_edgeEquiv]

end ContractContract

end Graph

namespace Graph.Iso

open EpsilonEridani.GraphIso

variable {α' β' : Type*} {H : Graph α' β'} {F' : Set β'}

/-- The equivalence on contracted vertices transports components of the spanning restriction. -/
noncomputable def contractIsoVertexEquiv (f : Iso G H) (F : Set β)
    (h : f.mapEdgeSet F = F') : V(G.contract F) ≃ V(H.contract F') :=
  (G.contractVertexEquiv F).symm.trans
    ((restrictIso f F h).connectedComponentEquiv.trans (H.contractVertexEquiv F'))

/-- The induced equivalence on contracted vertices maps the class of `x` to the class of its
image under the original isomorphism. -/
@[simp]
theorem contractIsoVertexEquiv_apply (f : Iso G H) (F : Set β)
    (h : f.mapEdgeSet F = F') (x : V(G)) :
    contractIsoVertexEquiv f F h (G.contractVertexMap F x) =
      H.contractVertexMap F' (f.vertexEquiv x) := by
  have hx : (x : α) ∈ V(G.restrict F) := by
    simpa only [vertexSet_restrict] using x.property
  have heq : G.contractVertexEquiv F ((G.restrict F).connectedComponentOf x hx) =
      G.contractVertexMap F x :=
    Subtype.ext (by rw [coe_contractVertexMap, Graph.contractVertexEquiv_connectedComponentOf])
  apply Subtype.ext
  simp [← heq, contractIsoVertexEquiv, connectedComponentEquiv_connectedComponentOf,
    Graph.contractVertexEquiv_connectedComponentOf, coe_restrictIso_vertexEquiv_apply,
    -contractVertex_eq_iff_of_mem]

/-- The inverse equivalence maps the class of a target vertex to the class of its preimage. -/
@[simp]
theorem contractIsoVertexEquiv_symm_apply (f : Iso G H) (F : Set β)
    (h : f.mapEdgeSet F = F') (y : V(H)) :
    (contractIsoVertexEquiv f F h).symm (contractVertexMap H F' y) =
      contractVertexMap G F (f.vertexEquiv.symm y) := by
  rw [Equiv.symm_apply_eq, contractIsoVertexEquiv_apply, Equiv.apply_symm_apply]

/-- The image of a contracted vertex is the class of an image vertex exactly when the original
contracted vertex is the class of the original vertex. -/
@[simp]
theorem contractVertex_eq_contractIsoVertexEquiv_iff (f : Iso G H) (F : Set β)
    (h : f.mapEdgeSet F = F') (z : V(G)) (u : V(G.contract F)) :
    H.contractVertex F' (f.vertexEquiv z) = (contractIsoVertexEquiv f F h u).val ↔
      G.contractVertex F z = u.val := by
  simpa only [contractIsoVertexEquiv_apply, ← Subtype.val_inj, coe_contractVertexMap] using
    (contractIsoVertexEquiv f F h).apply_eq_iff_eq (x := contractVertexMap G F z) (y := u)

/-- The equivalence on surviving edges, obtained by restricting the original edge equivalence. -/
def contractIsoEdgeEquiv (f : Iso G H) (F : Set β) (h : f.mapEdgeSet F = F') :
    E(G.contract F) ≃ E(H.contract F') :=
  (Set.equivOfEq (by simp)).trans
    ((subgraphIsoOfEq f ⟨G.deleteEdges F, deleteEdges_le⟩
      (T := H.deleteEdges F') (by rw [mapSubgraph_deleteEdges_self, h])).edgeEquiv.trans
        (Set.equivOfEq (by simp)))

/-- Surviving edge identities are transported by the original isomorphism. -/
@[simp]
theorem coe_contractIsoEdgeEquiv_apply (f : Iso G H) (F : Set β)
    (h : f.mapEdgeSet F = F') (e : E(G.contract F)) :
    (contractIsoEdgeEquiv f F h e).val =
      f.edgeEquiv (contractEdgeEmbedding G F e) := by
  simp only [contractIsoEdgeEquiv, Equiv.trans_apply, Set.equivOfEq_apply]
  exact coe_subgraphIsoOfEq_edgeEquiv_apply f ⟨G.deleteEdges F, deleteEdges_le⟩ _ _

/-- The inverse equivalence on surviving edges acts by the original inverse edge equivalence. -/
@[simp]
theorem coe_contractIsoEdgeEquiv_symm_apply (f : Iso G H) (F : Set β)
    (h : f.mapEdgeSet F = F') (e : E(H.contract F')) :
    ((contractIsoEdgeEquiv f F h).symm e).val =
      f.edgeEquiv.symm (contractEdgeEmbedding H F' e) := by
  simp only [contractIsoEdgeEquiv, Equiv.symm_trans_apply, Set.equivOfEq_symm_apply]
  exact coe_subgraphIsoOfEq_edgeEquiv_symm_apply f ⟨G.deleteEdges F, deleteEdges_le⟩ _ _

/-- Isomorphic multigraphs contracted along corresponding edge sets are isomorphic.
The induced maps transport surviving edges and quotient classes. -/
noncomputable def contractIso (f : Iso G H) (F : Set β) (h : f.mapEdgeSet F = F') :
    Iso (G.contract F) (H.contract F') where
  vertexEquiv := contractIsoVertexEquiv f F h
  edgeEquiv := contractIsoEdgeEquiv f F h
  map_isLink_iff e x y := by
    let e₀ := contractEdgeEmbedding G F e
    have he : (e : β) ∉ F := by
      simpa only [coe_contractEdgeEmbedding] using contractEdgeEmbedding_notMem G F e
    have he' : (f.edgeEquiv e₀ : β') ∉ F' := by simpa [e₀, ← h] using he
    simp only [coe_contractIsoEdgeEquiv_apply, contract_isLink_iff]
    rw [and_iff_right he', and_iff_right he]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      let a₀ : V(H) := ⟨a, hab.left_mem⟩
      let b₀ : V(H) := ⟨b, hab.right_mem⟩
      refine ⟨f.vertexEquiv.symm a₀, f.vertexEquiv.symm b₀, ?_, ?_, ?_⟩
      · simpa [a₀, b₀, e₀] using f.symm.map_isLink hab
      · exact (contractVertex_eq_contractIsoVertexEquiv_iff f F h (f.vertexEquiv.symm a₀) x).mp
          (by simpa only [Equiv.apply_symm_apply] using ha)
      · exact (contractVertex_eq_contractIsoVertexEquiv_iff f F h (f.vertexEquiv.symm b₀) y).mp
          (by simpa only [Equiv.apply_symm_apply] using hb)
    · rintro ⟨a, b, hab, ha, hb⟩
      let a₀ : V(G) := ⟨a, hab.left_mem⟩
      let b₀ : V(G) := ⟨b, hab.right_mem⟩
      exact ⟨f.vertexEquiv a₀, f.vertexEquiv b₀, f.map_isLink hab,
        (contractVertex_eq_contractIsoVertexEquiv_iff f F h a₀ x).mpr ha,
        (contractVertex_eq_contractIsoVertexEquiv_iff f F h b₀ y).mpr hb⟩

/-- The vertex equivalence of the contracted graph isomorphism is the transport of classes. -/
@[simp]
theorem contractIso_vertexEquiv (f : Iso G H) (F : Set β) (h : f.mapEdgeSet F = F') :
    (contractIso f F h).vertexEquiv = contractIsoVertexEquiv f F h := (rfl)

/-- The edge equivalence of the contracted graph isomorphism is the transport of surviving edges. -/
@[simp]
theorem contractIso_edgeEquiv (f : Iso G H) (F : Set β) (h : f.mapEdgeSet F = F') :
    (contractIso f F h).edgeEquiv = contractIsoEdgeEquiv f F h := (rfl)

end Graph.Iso

namespace Graph

variable {F' : Set β}

/-- Contractions of `G` by two sets that contain the same edges of `G` are isomorphic, by the
identity on edges and on representatives of vertex classes. -/
noncomputable def contractIsoOfInterEq (h : F ∩ E(G) = F' ∩ E(G)) :
    Iso (G.contract F) (G.contract F') :=
  -- Both contractions are isomorphic to the contraction by the common intersection with `E(G)`.
  ((Iso.refl G).contractIso F rfl).trans
    ((Iso.refl G).contractIso F' (by rw [Iso.mapEdgeSet_refl, Iso.mapEdgeSet_refl, h])).symm

/-- The isomorphism sends the class of a vertex `x` in one contraction to its class in the other. -/
@[simp]
theorem contractIsoOfInterEq_vertexEquiv_apply (h : F ∩ E(G) = F' ∩ E(G)) (x : V(G)) :
    (contractIsoOfInterEq h).vertexEquiv (G.contractVertexMap F x) = G.contractVertexMap F' x := by
  simp [contractIsoOfInterEq]

/-- The isomorphism keeps every edge. -/
@[simp]
theorem coe_contractIsoOfInterEq_edgeEquiv_apply (h : F ∩ E(G) = F' ∩ E(G))
    (e : E(G.contract F)) : ((contractIsoOfInterEq h).edgeEquiv e : β) = e := by
  simp [contractIsoOfInterEq]

/-- The inverse isomorphism sends the class of a vertex `x` to its class in the first
contraction. -/
@[simp]
theorem contractIsoOfInterEq_vertexEquiv_symm_apply (h : F ∩ E(G) = F' ∩ E(G)) (x : V(G)) :
    (contractIsoOfInterEq h).vertexEquiv.symm (G.contractVertexMap F' x) =
      G.contractVertexMap F x := by
  rw [Equiv.symm_apply_eq, contractIsoOfInterEq_vertexEquiv_apply]

/-- The inverse isomorphism keeps every edge. -/
@[simp]
theorem coe_contractIsoOfInterEq_edgeEquiv_symm_apply (h : F ∩ E(G) = F' ∩ E(G))
    (e : E(G.contract F')) : ((contractIsoOfInterEq h).edgeEquiv.symm e : β) = e := by
  rw [← coe_contractIsoOfInterEq_edgeEquiv_apply h, Equiv.apply_symm_apply]

end Graph
