/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Combinatorics.Graph.Maps
public import EpsilonEridani.Mathematics.Graph.Component
public import EpsilonEridani.Mathematics.Graph.Delete
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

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

The quotient map, descent of vertex functions and preservation of connectedness parallel the
Serre-graph collapse formalization in `TauCeti.Combinatorics.Graph.Serre.Collapse`.
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G : Graph α β} {F : Set β} {x y : α} {e : β}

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

private def contractVertexOn (G : Graph α β) (F : Set β) :
    V(G.restrict F) → V(G.contract F) := fun x =>
  ⟨G.contractVertex F x, contractVertex_mem_vertexSet_iff.mpr (by simpa using x.property)⟩

private theorem contractVertexOn_eq_iff (G : Graph α β) (F : Set β)
    (x y : V(G.restrict F)) :
    contractVertexOn G F x = contractVertexOn G F y ↔ (G.restrict F).Reachable x y :=
  Subtype.ext_iff.trans (contractVertex_eq_iff_of_mem (by simpa using x.property))

private theorem contractVertexOn_surjective (G : Graph α β) (F : Set β) :
    Function.Surjective (contractVertexOn G F) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, hx, rfl⟩ := vertexSet_contract G F ▸ hq
  exact ⟨⟨x, by simpa using hx⟩, rfl⟩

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
  simp only [contractVertexOn]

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

end Graph
