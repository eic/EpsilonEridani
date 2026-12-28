/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.Contract.Basic
public import Mathlib.Combinatorics.Graph.Lattice

/-!
# The subgraphs of an edge contraction

The subgraphs of `G.contract F` correspond to the subgraphs `H` of `G` that contain, with a
vertex, every edge of `F` at that vertex. This condition says that `H.restrict F` is a closed
subgraph of `G.restrict F`, that is, a union of its connected components, and is written
`H.restrict F ≤c G.restrict F`. The correspondence is the analogue for multigraphs of the
correspondence between the subgroups of a quotient group and the subgroups containing the kernel.

When `F` consists of the edges of a family of connected subgraphs, the condition says that each
member of the family is contained in `H` or disjoint from it. In this form the correspondence
compares nested families of subgraphs of `G` with families of subgraphs of a contraction of `G`.

## Main definitions

* `Graph.contractSubgraph G F H`: the image in `G.contract F` of a subgraph `H` of `G`.
* `Graph.contractPreimage G F K`: the largest subgraph of `G` whose image is the subgraph `K` of
  `G.contract F`.
* `Graph.contractSubgraphOrderIso G F`: the order isomorphism between the subgraphs `H ≤ G` with
  `H.restrict F ≤c G.restrict F` and the subgraphs of `G.contract F`.
* `Graph.contractSubgraphIso`: the image of `H` is isomorphic to the contraction `H.contract F`.

## Main statements

* `Graph.disjoint_contractSubgraph_iff`: the correspondence preserves and reflects disjointness.
* `Graph.isClosedSubgraph_restrict_biUnion_edgeSet_iff`: the condition for the edges of a family of
  connected subgraphs.
-/

public section

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {G H H' : Graph α β} {F : Set β} {x y : α} {e : β}
  {K : Graph (Quot (G.restrict F).Reachable) β}

/-! ### Images -/

/-- The image of a subgraph `H` of `G` in the contraction `G.contract F`: its vertices are the
classes of the vertices of `H`, and its edges are the edges of `H` outside `F`. -/
def contractSubgraph (G : Graph α β) (F : Set β) (H : Graph α β) :
    Graph (Quot (G.restrict F).Reachable) β :=
  (H.map (G.contractVertex F)).deleteEdges F

@[simp, grind =]
theorem vertexSet_contractSubgraph (G : Graph α β) (F : Set β) (H : Graph α β) :
    V(G.contractSubgraph F H) = G.contractVertex F '' V(H) := by
  simp [contractSubgraph]

@[simp, grind =]
theorem edgeSet_contractSubgraph (G : Graph α β) (F : Set β) (H : Graph α β) :
    E(G.contractSubgraph F H) = E(H) \ F := by
  simp [contractSubgraph]

@[simp, grind =]
theorem contractSubgraph_isLink_iff {u v : Quot (G.restrict F).Reachable} :
    (G.contractSubgraph F H).IsLink e u v ↔
      e ∉ F ∧ ∃ a b, H.IsLink e a b ∧ G.contractVertex F a = u ∧ G.contractVertex F b = v := by
  simp [contractSubgraph, Relation.map_apply, eq_comm, and_comm]

/-- The image of the whole graph is the contraction. -/
@[simp]
theorem contractSubgraph_self (G : Graph α β) (F : Set β) :
    G.contractSubgraph F G = G.contract F :=
  Graph.ext (by simp) fun e u v => by simp

/-- Taking images in a contraction is monotone. -/
@[gcongr]
theorem contractSubgraph_mono (h : H ≤ H') : G.contractSubgraph F H ≤ G.contractSubgraph F H' :=
  deleteEdges_mono_left (h.map _) F

/-- The image of a subgraph of `G` is a subgraph of the contraction. -/
theorem contractSubgraph_le (h : H ≤ G) : G.contractSubgraph F H ≤ G.contract F :=
  (contractSubgraph_mono h).trans_eq (contractSubgraph_self G F)

/-- The class of a vertex `x` lies in the image of `H` exactly when `x` lies in `H`, if `H`
contains with a vertex every edge of `F` at that vertex. -/
theorem contractVertex_mem_vertexSet_contractSubgraph_iff
    (hF : H.restrict F ≤c G.restrict F) :
    G.contractVertex F x ∈ V(G.contractSubgraph F H) ↔ x ∈ V(H) := by
  rw [vertexSet_contractSubgraph]
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨y, hy, hyx⟩
  rcases contractVertex_eq_iff.mp hyx with rfl | hr
  · exact hy
  · exact hF.mem_vertexSet_of_reachable hy hr

/-- Images of subgraphs are disjoint exactly when the subgraphs are, if one of them contains with a
vertex every edge of `F` at that vertex. -/
theorem disjoint_contractSubgraph_iff (hF : H.restrict F ≤c G.restrict F) :
    Disjoint (G.contractSubgraph F H) (G.contractSubgraph F H') ↔ Disjoint H H' := by
  simp only [Graph.disjoint_iff, Set.disjoint_right]
  rw [vertexSet_contractSubgraph G F H', forall_mem_image]
  simp only [contractVertex_mem_vertexSet_contractSubgraph_iff hF]

/-! ### Preimages -/

/-- The preimage in `G` of a subgraph `K` of the contraction `G.contract F`: its vertices are those
whose class lies in `K`, and its edges are the edges of `K` together with the edges of `F` between
its vertices. -/
def contractPreimage (G : Graph α β) (F : Set β)
    (K : Graph (Quot (G.restrict F).Reachable) β) : Graph α β :=
  (G.restrict (E(K) ∪ F)).induce (V(G) ∩ G.contractVertex F ⁻¹' V(K))

@[simp, grind =]
theorem vertexSet_contractPreimage (G : Graph α β) (F : Set β)
    (K : Graph (Quot (G.restrict F).Reachable) β) :
    V(G.contractPreimage F K) = V(G) ∩ G.contractVertex F ⁻¹' V(K) := (rfl)

/-- The preimage of a graph on the classes is a subgraph of `G`. -/
@[simp]
theorem contractPreimage_le (G : Graph α β) (F : Set β)
    (K : Graph (Quot (G.restrict F).Reachable) β) : G.contractPreimage F K ≤ G :=
  (induce_le inter_subset_left).trans restrict_le

/-- The links of the preimage of `K` are the links of `G` by an edge of `K`, and those by an edge
of `F` at a vertex whose class lies in `K`. -/
theorem contractPreimage_isLink_iff (hK : K ≤ G.contract F) :
    (G.contractPreimage F K).IsLink e x y ↔
      G.IsLink e x y ∧ (e ∈ E(K) ∨ e ∈ F ∧ G.contractVertex F x ∈ V(K)) := by
  simp only [contractPreimage, induce_isLink, restrict_isLink, mem_union, mem_inter_iff,
    mem_preimage]
  constructor
  · rintro ⟨⟨he, hl⟩, hx, -⟩
    exact ⟨hl, he.imp_right fun h => ⟨h, hx.2⟩⟩
  · rintro ⟨hl, he | ⟨he, hx⟩⟩
    · have heF : e ∉ F := by
        have := hK.edgeSet_mono he
        simp only [edgeSet_contract, mem_sdiff] at this
        exact this.2
      have hl' := (IsSubgraph.isLink_iff hK he).mpr (IsLink.contract hl heF)
      exact ⟨⟨.inl he, hl⟩, ⟨hl.left_mem, hl'.left_mem⟩, ⟨hl.right_mem, hl'.right_mem⟩⟩
    · exact ⟨⟨.inr he, hl⟩, ⟨hl.left_mem, hx⟩, ⟨hl.right_mem, hl.contractVertex_eq he ▸ hx⟩⟩

/-- A subgraph of `G` has image in `K` exactly when it lies in the preimage of `K`. In particular
the preimage of `K` is the largest subgraph of `G` with image `K`. -/
theorem contractSubgraph_le_iff (hH : H ≤ G) (hK : K ≤ G.contract F) :
    G.contractSubgraph F H ≤ K ↔ H ≤ G.contractPreimage F K := by
  refine ⟨fun h => ⟨fun x hx => ⟨hH.vertexSet_mono hx, h.vertexSet_mono ?_⟩, fun e x y hl => ?_⟩,
    fun h => ?_⟩
  · exact vertexSet_contractSubgraph G F H ▸ mem_image_of_mem _ hx
  · refine (contractPreimage_isLink_iff hK).mpr ⟨hl.mono hH, ?_⟩
    by_cases he : e ∈ F
    · exact .inr ⟨he, h.vertexSet_mono
        (vertexSet_contractSubgraph G F H ▸ mem_image_of_mem _ hl.left_mem)⟩
    · exact .inl (h.edgeSet_mono (edgeSet_contractSubgraph G F H ▸ ⟨hl.edge_mem, he⟩))
  · refine (Compatible.of_le_le (contractSubgraph_le hH) hK).le_iff.mpr ⟨?_, ?_⟩
    · rw [vertexSet_contractSubgraph]
      rintro _ ⟨x, hx, rfl⟩
      exact (h.vertexSet_mono hx).2
    · rw [edgeSet_contractSubgraph]
      rintro e ⟨he, heF⟩
      obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
      exact ((contractPreimage_isLink_iff hK).mp (hl.mono h)).2.resolve_right fun h' => heF h'.1

/-- Preimages contain with a vertex every edge of `F` at that vertex. -/
theorem isClosedSubgraph_restrict_contractPreimage (hK : K ≤ G.contract F) :
    (G.contractPreimage F K).restrict F ≤c G.restrict F := by
  refine .mk' (restrict_mono_left (G.contractPreimage_le F K) F) ?_
  rintro e x ⟨y, he, hl⟩ hx
  exact IsLink.edge_mem (x := x) (y := y)
    ⟨he, (contractPreimage_isLink_iff hK).mpr ⟨hl, .inr ⟨he, hx.2⟩⟩⟩

/-- The image of the preimage of a subgraph of the contraction is that subgraph. -/
@[simp]
theorem contractSubgraph_contractPreimage (hK : K ≤ G.contract F) :
    G.contractSubgraph F (G.contractPreimage F K) = K := by
  refine (Compatible.of_le_le (contractSubgraph_le (G.contractPreimage_le F K)) hK).ext ?_ ?_
  · rw [vertexSet_contractSubgraph, vertexSet_contractPreimage, image_inter_preimage,
      ← vertexSet_contract, inter_eq_right]
    exact hK.vertexSet_mono
  · ext e
    rw [edgeSet_contractSubgraph]
    constructor
    · rintro ⟨he, heF⟩
      obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
      exact ((contractPreimage_isLink_iff hK).mp hl).2.resolve_right fun h => heF h.1
    · intro he
      have heG := hK.edgeSet_mono he
      rw [edgeSet_contract] at heG
      obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet heG.1
      exact ⟨((contractPreimage_isLink_iff hK).mpr ⟨hl, .inl he⟩).edge_mem, heG.2⟩

/-- The preimage of the image of `H` is `H`, if `H` contains with a vertex every edge of `F` at that
vertex. -/
theorem contractPreimage_contractSubgraph (hH : H ≤ G) (hF : H.restrict F ≤c G.restrict F) :
    G.contractPreimage F (G.contractSubgraph F H) = H := by
  have hv {x} := contractVertex_mem_vertexSet_contractSubgraph_iff (x := x) hF
  refine Graph.ext ?_ fun e x y => ?_
  · ext x
    simp only [vertexSet_contractPreimage, mem_inter_iff, mem_preimage, hv]
    exact and_iff_right_of_imp fun h => hH.vertexSet_mono h
  · rw [contractPreimage_isLink_iff (contractSubgraph_le hH), hv, edgeSet_contractSubgraph,
      hH.isLink_iff']
    refine and_congr_right fun hl => ⟨?_, fun he => ?_⟩
    · rintro (h | ⟨he, hx⟩)
      · exact h.1
      · exact (hF.closed (e := e) (x := x) ⟨y, he, hl⟩ hx).1
    · by_cases heF : e ∈ F
      · exact .inr ⟨heF, ((IsSubgraph.isLink_iff hH he).mpr hl).left_mem⟩
      · exact .inl ⟨he, heF⟩

/-! ### The correspondence -/

/-- **Correspondence of subgraphs under contraction.** The subgraphs `H` of `G` that contain with a
vertex every edge of `F` at that vertex are in order-preserving bijection with the subgraphs of
`G.contract F`. -/
def contractSubgraphOrderIso (G : Graph α β) (F : Set β) :
    {H : Graph α β // H ≤ G ∧ H.restrict F ≤c G.restrict F} ≃o Iic (G.contract F) where
  toFun H := ⟨G.contractSubgraph F H, contractSubgraph_le H.property.1⟩
  invFun K := ⟨G.contractPreimage F K, G.contractPreimage_le F K,
    isClosedSubgraph_restrict_contractPreimage K.property⟩
  left_inv H := Subtype.ext (contractPreimage_contractSubgraph H.property.1 H.property.2)
  right_inv K := Subtype.ext (contractSubgraph_contractPreimage K.property)
  map_rel_iff' {H H'} :=
    (contractSubgraph_le_iff H.property.1 (contractSubgraph_le H'.property.1)).trans <| by
      rw [contractPreimage_contractSubgraph H'.property.1 H'.property.2, Subtype.coe_le_coe]

@[simp]
theorem coe_contractSubgraphOrderIso_apply
    (H : {H : Graph α β // H ≤ G ∧ H.restrict F ≤c G.restrict F}) :
    (G.contractSubgraphOrderIso F H : Graph (Quot (G.restrict F).Reachable) β) =
      G.contractSubgraph F H := (rfl)

@[simp]
theorem coe_contractSubgraphOrderIso_symm_apply (K : Iic (G.contract F)) :
    ((G.contractSubgraphOrderIso F).symm K : Graph α β) = G.contractPreimage F K := (rfl)

/-- The edges of the preimage outside `F` are the edges of the subgraph of the contraction. -/
theorem edgeSet_contractPreimage_sdiff (hK : K ≤ G.contract F) :
    E(G.contractPreimage F K) \ F = E(K) := by
  rw [← edgeSet_contractSubgraph G F, contractSubgraph_contractPreimage hK]

/-! ### Comparison with the contraction of the subgraph -/

private def contractSubgraphVertexOn (G : Graph α β) (F : Set β) (H : Graph α β) :
    V(H.restrict F) → V(G.contractSubgraph F H) := fun x =>
  ⟨G.contractVertex F x, vertexSet_contractSubgraph G F H ▸
    mem_image_of_mem _ (by simpa using x.property)⟩

private theorem contractSubgraphVertexOn_surjective (G : Graph α β) (F : Set β) (H : Graph α β) :
    Function.Surjective (contractSubgraphVertexOn G F H) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, hx, rfl⟩ := vertexSet_contractSubgraph G F H ▸ hq
  exact ⟨⟨x, by simpa using hx⟩, rfl⟩

private noncomputable def contractSubgraphVertexEquiv (hF : H.restrict F ≤c G.restrict F) :
    V(H.contract F) ≃ V(G.contractSubgraph F H) :=
  (H.contractVertexEquiv F).symm.trans
    (ConnectedComponent.equivOfSurjective (contractSubgraphVertexOn G F H)
      (fun x _ => Subtype.ext_iff.trans <| (contractVertex_eq_iff_of_mem
        (restrict_le.vertexSet_mono (hF.le.vertexSet_mono x.property))).trans
          (hF.reachable_iff x.property).symm)
      (contractSubgraphVertexOn_surjective G F H))

private theorem coe_contractSubgraphVertexEquiv_apply (hF : H.restrict F ≤c G.restrict F)
    (u : V(H.contract F)) (hu : H.contractVertex F x = u) :
    (contractSubgraphVertexEquiv hF u : Quot (G.restrict F).Reachable) = G.contractVertex F x := by
  have hx : x ∈ V(H.restrict F) := by
    simpa using contractVertex_mem_vertexSet_iff.mp (hu ▸ u.property)
  have heq : H.contractVertexEquiv F ((H.restrict F).connectedComponentOf x hx) = u :=
    Subtype.ext ((contractVertexEquiv_connectedComponentOf hx).trans hu)
  rw [← heq, contractSubgraphVertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    ConnectedComponent.equivOfSurjective_connectedComponentOf, contractSubgraphVertexOn]

/-- The image of `H` in the contraction of `G` by `F` is isomorphic to the contraction of `H` by
`F`, if `H` contains with a vertex every edge of `F` at that vertex. The isomorphism is the
identity on edges. -/
noncomputable def contractSubgraphIso (hF : H.restrict F ≤c G.restrict F) :
    Iso (H.contract F) (G.contractSubgraph F H) where
  vertexEquiv := contractSubgraphVertexEquiv hF
  edgeEquiv := Set.equivOfEq (by simp)
  map_isLink_iff e u v := by
    have hinj {a : α} (ha : a ∈ V(H)) (u : V(H.contract F)) :
        G.contractVertex F a = contractSubgraphVertexEquiv hF u ↔ H.contractVertex F a = u := by
      let a' : V(H.contract F) := ⟨H.contractVertex F a, contractVertex_mem_vertexSet_iff.mpr ha⟩
      rw [← coe_contractSubgraphVertexEquiv_apply hF a' rfl, Subtype.val_inj,
        Equiv.apply_eq_iff_eq, ← Subtype.val_inj]
    rw [contractSubgraph_isLink_iff, contract_isLink_iff]
    refine and_congr Iff.rfl (exists₂_congr fun a b => and_congr_right fun hl => ?_)
    rw [hinj hl.left_mem, hinj hl.right_mem]

/-- The isomorphism from `H.contract F` to the image of `H` sends the class of a vertex `x` in the
contraction of `H` to its class in the contraction of `G`. -/
@[simp]
theorem coe_contractSubgraphIso_vertexEquiv_apply (hF : H.restrict F ≤c G.restrict F)
    (x : V(H)) :
    ((contractSubgraphIso hF).vertexEquiv ⟨H.contractVertex F x,
      contractVertex_mem_vertexSet_iff.mpr x.property⟩ : Quot (G.restrict F).Reachable) =
        G.contractVertex F x :=
  coe_contractSubgraphVertexEquiv_apply hF _ rfl

/-- The isomorphism from `H.contract F` to the image of `H` keeps every edge. -/
@[simp]
theorem coe_contractSubgraphIso_edgeEquiv_apply (hF : H.restrict F ≤c G.restrict F)
    (e : E(H.contract F)) : ((contractSubgraphIso hF).edgeEquiv e : β) = e := (rfl)

/-! ### Families of connected subgraphs -/

/-- For a family `M` of connected subgraphs of `G`, a subgraph `H` contains with a vertex every
edge of the family at that vertex exactly when each member is contained in `H` or disjoint from
`H`. -/
theorem isClosedSubgraph_restrict_biUnion_edgeSet_iff {M : Set (Graph α β)} (hM : M ⊆ Iic G)
    (hc : ∀ γ ∈ M, γ.Connected) (hH : H ≤ G) :
    H.restrict (⋃ γ ∈ M, E(γ)) ≤c G.restrict (⋃ γ ∈ M, E(γ)) ↔
      ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H := by
  constructor
  · intro h γ hγ
    refine or_iff_not_imp_right.mpr fun hd => ?_
    rw [Graph.disjoint_iff, not_disjoint_iff] at hd
    obtain ⟨x, hxγ, hxH⟩ := hd
    -- The part of `γ` inside `H` is a closed subgraph of the connected graph `γ`.
    have hcl : γ ⊓ H ≤c γ := .mk' inf_le_left fun e y hy hyH => by
      obtain ⟨z, hl⟩ := hy
      have he : e ∈ ⋃ γ ∈ M, E(γ) := mem_iUnion₂.mpr ⟨γ, hγ, hl.edge_mem⟩
      have hlH := (IsClosedSubgraph.isLink_congr (H := H.restrict _) hyH.2 h).mpr
        ⟨he, hl.mono (hM hγ)⟩
      exact IsLink.edge_mem (x := y) (y := z) (inf_isLink.mpr ⟨hl, hlH.2⟩)
    exact inf_eq_left.mp ((hc γ hγ).ext_of_isClosedSubgraph hcl (by simpa using ⟨x, hxγ, hxH⟩))
  · intro h
    refine .mk' (restrict_mono_left hH _) ?_
    rintro e x ⟨y, he, hl⟩ hx
    obtain ⟨γ, hγ, heγ⟩ := mem_iUnion₂.mp he
    have hxγ : x ∈ V(γ) := ((IsSubgraph.isLink_iff (hM hγ) heγ).mpr hl).left_mem
    refine ⟨((h γ hγ).resolve_right ?_).edgeSet_mono heγ, he⟩
    exact not_disjoint_of_mem_mem hxγ hx

end Graph
