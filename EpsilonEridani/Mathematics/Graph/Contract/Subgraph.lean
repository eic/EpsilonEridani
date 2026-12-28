/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.Contract.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Combinatorics.Graph.Lattice
import EpsilonEridani.Mathematics.Data.Set.Pairwise.Basic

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
* `Graph.contractSubgraphIso`: the image of `H` is isomorphic to the contraction `H.contract F`;
  `Graph.contractSubgraphBiUnionIso` is the version for the edges of a family of subgraphs.
* `Graph.contractContractSubgraphIso`: contracting a family `M` and then the images of the
  members of a family `N` outside `M` is isomorphic to contracting `N`, when the edges of `M` lie
  among the edges of `N`.

## Main statements

* `Graph.disjoint_contractSubgraph_iff`: the correspondence preserves and reflects disjointness.
* `Graph.isClosedSubgraph_restrict_biUnion_edgeSet_iff`: the condition for the edges of a family of
  connected subgraphs.
* `Graph.image_contractPreimage_image_contractSubgraph_union`,
  `Graph.image_contractSubgraph_image_contractPreimage_union_sdiff`: the families of disjoint
  subgraphs above `M` are recovered from their images in the contraction by `M`, and conversely.

## References

* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2: the contraction of
  a family of renormalisation parts and the coproduct of graphs these identities serve.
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

instance [Finite V(H)] : Finite V(G.contractSubgraph F H) := by
  rw [vertexSet_contractSubgraph]
  exact ((toFinite V(H)).image _).to_subtype

instance [Finite E(H)] : Finite E(G.contractSubgraph F H) := by
  rw [edgeSet_contractSubgraph]
  exact (toFinite E(H)).sdiff.to_subtype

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
-- `simp↓`: the subterm lemma `vertexSet_contractSubgraph` would otherwise rewrite the vertex set.
@[simp↓]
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

instance [Finite V(G)] : Finite V(G.contractPreimage F K) :=
  ((toFinite V(G)).subset (G.contractPreimage_le F K).vertexSet_mono).to_subtype

instance [Finite E(G)] : Finite E(G.contractPreimage F K) :=
  ((toFinite E(G)).subset (G.contractPreimage_le F K).edgeSet_mono).to_subtype

/-- Taking preimages of subgraphs of a contraction is monotone. -/
@[gcongr]
theorem contractPreimage_mono {K' : Graph (Quot (G.restrict F).Reachable) β} (h : K ≤ K') :
    G.contractPreimage F K ≤ G.contractPreimage F K' := by
  refine ⟨inter_subset_inter_right _ (preimage_mono h.vertexSet_mono), fun e x y hl => ?_⟩
  simp only [contractPreimage, induce_isLink, restrict_isLink] at hl ⊢
  exact ⟨⟨hl.1.1.imp_left fun he => h.edgeSet_mono he, hl.1.2⟩,
    ⟨hl.2.1.1, h.vertexSet_mono hl.2.1.2⟩, ⟨hl.2.2.1, h.vertexSet_mono hl.2.2.2⟩⟩

/-- The links of the preimage of `K` are the links of `G` by an edge of `K`, and those by an edge
of `F` at a vertex whose class lies in `K`. -/
@[simp]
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

/-- The edges of the preimage of `K` are the edges of `K` and the edges of `F` at a vertex whose
class lies in `K`. -/
@[simp]
theorem mem_edgeSet_contractPreimage_iff (hK : K ≤ G.contract F) :
    e ∈ E(G.contractPreimage F K) ↔
      e ∈ E(K) ∨ e ∈ F ∧ ∃ x y, G.IsLink e x y ∧ G.contractVertex F x ∈ V(K) := by
  constructor
  · intro he
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
    obtain ⟨hl, h⟩ := (contractPreimage_isLink_iff hK).mp hl
    exact h.imp_right fun ⟨heF, hx⟩ => ⟨heF, x, y, hl, hx⟩
  · rintro (he | ⟨he, x, y, hl, hx⟩)
    · obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet
        (sdiff_subset (G.edgeSet_contract F ▸ hK.edgeSet_mono he))
      exact ((contractPreimage_isLink_iff hK).mpr ⟨hl, .inl he⟩).edge_mem
    · exact ((contractPreimage_isLink_iff hK).mpr ⟨hl, .inr ⟨he, hx⟩⟩).edge_mem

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

/-- The preimage of the whole contraction is `G`. -/
@[simp]
theorem contractPreimage_contract (G : Graph α β) (F : Set β) :
    G.contractPreimage F (G.contract F) = G :=
  (G.contractPreimage_le F _).antisymm <| (contractSubgraph_le_iff le_rfl le_rfl).mp
    (contractSubgraph_self G F).le

/-- Preimages contain with a vertex every edge of `F` at that vertex. -/
theorem isClosedSubgraph_restrict_contractPreimage (G : Graph α β) (F : Set β)
    (K : Graph (Quot (G.restrict F).Reachable) β) :
    (G.contractPreimage F K).restrict F ≤c G.restrict F := by
  refine .mk' (restrict_mono_left (G.contractPreimage_le F K) F) ?_
  rintro e x ⟨y, he, hl⟩ hx
  have hl' : (G.contractPreimage F K).IsLink e x y := by
    simp only [contractPreimage, induce_isLink, restrict_isLink]
    exact ⟨⟨.inr he, hl⟩, hx, hl.right_mem, (hl.contractVertex_eq he).subst hx.2⟩
  exact IsLink.edge_mem (x := x) (y := y) ⟨he, hl'⟩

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
@[simp]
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

/-- The image of a subgraph `H` of `G` is the whole contraction exactly when `H` is `G`, if `H`
contains with a vertex every edge of `F` at that vertex. -/
theorem contractSubgraph_eq_contract_iff (hH : H ≤ G) (hF : H.restrict F ≤c G.restrict F) :
    G.contractSubgraph F H = G.contract F ↔ H = G := by
  refine ⟨fun h => ?_, fun h => by rw [h, contractSubgraph_self]⟩
  rw [← contractPreimage_contractSubgraph hH hF, h, contractPreimage_contract]

/-! ### The correspondence -/

/-- **Correspondence of subgraphs under contraction.** The subgraphs `H` of `G` that contain with a
vertex every edge of `F` at that vertex are in order-preserving bijection with the subgraphs of
`G.contract F`. -/
def contractSubgraphOrderIso (G : Graph α β) (F : Set β) :
    {H : Graph α β // H ≤ G ∧ H.restrict F ≤c G.restrict F} ≃o Iic (G.contract F) where
  toFun H := ⟨G.contractSubgraph F H, contractSubgraph_le H.property.1⟩
  invFun K := ⟨G.contractPreimage F K, G.contractPreimage_le F K,
    G.isClosedSubgraph_restrict_contractPreimage F K⟩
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

/-- The inverse isomorphism sends the class of a vertex `x` of `H` in the contraction of `G` to its
class in the contraction of `H`. -/
@[simp]
theorem coe_contractSubgraphIso_vertexEquiv_symm_apply (hF : H.restrict F ≤c G.restrict F)
    (x : V(H)) :
    ((contractSubgraphIso hF).vertexEquiv.symm ⟨G.contractVertex F x,
      (contractVertex_mem_vertexSet_contractSubgraph_iff hF).mpr x.property⟩ :
        Quot (H.restrict F).Reachable) = H.contractVertex F x := by
  have hx : (contractSubgraphIso hF).vertexEquiv.symm ⟨G.contractVertex F x,
      (contractVertex_mem_vertexSet_contractSubgraph_iff hF).mpr x.property⟩ =
        ⟨H.contractVertex F x, contractVertex_mem_vertexSet_iff.mpr x.property⟩ :=
    (Equiv.symm_apply_eq _).mpr (Subtype.ext (coe_contractSubgraphIso_vertexEquiv_apply hF x).symm)
  exact congrArg Subtype.val hx

/-- The inverse isomorphism from the image of `H` to `H.contract F` keeps every edge. -/
@[simp]
theorem coe_contractSubgraphIso_edgeEquiv_symm_apply (hF : H.restrict F ≤c G.restrict F)
    (e : E(G.contractSubgraph F H)) :
    ((contractSubgraphIso hF).edgeEquiv.symm e : β) = e := (rfl)

/-! ### Families of subgraphs -/

section Family

variable {γ : Graph α β} {M N : Set (Graph α β)}

/-- A connected subgraph `γ` of `G` with edges in `F` is contained in `H` or disjoint from it, if
`H` contains with a vertex every edge of `F` at that vertex. -/
theorem Connected.le_or_disjoint_of_isClosedSubgraph_restrict (hc : γ.Connected) (hγ : γ ≤ G)
    (hγF : E(γ) ⊆ F) (hF : H.restrict F ≤c G.restrict F) : γ ≤ H ∨ Disjoint γ H := by
  refine or_iff_not_imp_right.mpr fun hd => ?_
  rw [Graph.disjoint_iff, not_disjoint_iff] at hd
  obtain ⟨x, hxγ, hxH⟩ := hd
  have hle : γ ≤ G.restrict F := (le_restrict_edgeSet hγ).trans (G.restrict_mono_right hγF)
  exact (hF.isInducedSubgraph.le_of_le_subset hle fun y hy =>
    hF.mem_vertexSet_of_reachable hxH (((hc.reachable hxγ hy).mono hle))).trans restrict_le

/-- If each member of a family `M` of subgraphs of `G` is contained in `H` or disjoint from `H`,
then `H` contains with a vertex every edge of the family at that vertex. -/
theorem isClosedSubgraph_restrict_biUnion_edgeSet (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) :
    H.restrict (⋃ γ ∈ M, E(γ)) ≤c G.restrict (⋃ γ ∈ M, E(γ)) := by
  refine .mk' (restrict_mono_left hH _) ?_
  rintro e x ⟨y, he, hl⟩ hx
  obtain ⟨γ, hγ, heγ⟩ := mem_iUnion₂.mp he
  have hxγ : x ∈ V(γ) := ((IsSubgraph.isLink_iff (hM hγ) heγ).mpr hl).left_mem
  exact ⟨((hMH γ hγ).resolve_right (not_disjoint_of_mem_mem hxγ hx)).edgeSet_mono heγ, he⟩

/-- For a family `M` of connected subgraphs of `G`, a subgraph `H` contains with a vertex every
edge of the family at that vertex exactly when each member is contained in `H` or disjoint from
`H`. -/
theorem isClosedSubgraph_restrict_biUnion_edgeSet_iff (hM : M ⊆ Iic G)
    (hc : ∀ γ ∈ M, γ.Connected) (hH : H ≤ G) :
    H.restrict (⋃ γ ∈ M, E(γ)) ≤c G.restrict (⋃ γ ∈ M, E(γ)) ↔
      ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H :=
  ⟨fun h γ hγ => (hc γ hγ).le_or_disjoint_of_isClosedSubgraph_restrict (hM hγ)
    (subset_biUnion_of_mem (u := fun γ : Graph α β => E(γ)) hγ) h,
    isClosedSubgraph_restrict_biUnion_edgeSet hM hH⟩

/-- The preimage of a subgraph of the contraction by the edges of a family `M` of connected
subgraphs of `G` contains each member of `M` or is disjoint from it. -/
theorem le_contractPreimage_or_disjoint (hM : M ⊆ Iic G) (hc : ∀ γ ∈ M, γ.Connected)
    (κ : Graph (Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) β) (hγ : γ ∈ M) :
    γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ ∨
      Disjoint γ (G.contractPreimage (⋃ γ ∈ M, E(γ)) κ) :=
  (isClosedSubgraph_restrict_biUnion_edgeSet_iff hM hc (G.contractPreimage_le _ κ)).mp
    (G.isClosedSubgraph_restrict_contractPreimage _ κ) γ hγ

/-- If each member of a family `M` of subgraphs of `G` is contained in `H` or disjoint from `H`,
then an edge of `H` in the family is an edge of a member contained in `H`. -/
theorem exists_mem_le_of_mem_biUnion_edgeSet (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) (he : e ∈ ⋃ γ ∈ M, E(γ)) (heH : e ∈ E(H)) :
    ∃ γ ∈ M, γ ≤ H ∧ e ∈ E(γ) := by
  obtain ⟨γ, hγ, heγ⟩ := mem_iUnion₂.mp he
  exact ⟨γ, hγ, (hMH γ hγ).resolve_right
    ((Compatible.of_le_le (hM hγ) hH).not_disjoint_of_mem_edgeSet heγ heH), heγ⟩

/-- A connected subgraph with an edge, all of whose edges belong to a family of pairwise disjoint
subgraphs, each contained in it or disjoint from it, is a member of the family. -/
theorem Connected.mem_of_edgeSet_subset_biUnion (hc : H.Connected) (hM : M ⊆ Iic G)
    (hdisj : M.PairwiseDisjoint id) (hH : H ≤ G) (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H)
    (hne : E(H).Nonempty) (hsub : E(H) ⊆ ⋃ γ ∈ M, E(γ)) : H ∈ M := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨γ, hγ, hle, heγ⟩ := exists_mem_le_of_mem_biUnion_edgeSet hM hH hMH (hsub he) he
  -- Every edge of `H` at a vertex of `γ` belongs to `γ`, since the members are disjoint.
  have hcl : γ ≤c H := .mk' hle fun f z ⟨w, hf⟩ hz => by
    obtain ⟨γ', hγ', hfγ'⟩ := mem_iUnion₂.mp (hsub hf.edge_mem)
    have hz' : z ∈ V(γ') := ((IsSubgraph.isLink_iff (hM hγ') hfγ').mpr (hf.mono hH)).left_mem
    exact hdisj.elim hγ hγ' (not_disjoint_of_mem_mem hz hz') ▸ hfγ'
  obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet heγ
  exact hc.ext_of_isClosedSubgraph hcl ⟨x, hl.left_mem⟩ ▸ hγ

/-- If each member of a family `M` of subgraphs of `G` is contained in `H` or disjoint from `H`,
then the edges of `H` in the family are the edges of the members contained in `H`. -/
theorem biUnion_edgeSet_sep_inter_edgeSet (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) :
    (⋃ γ ∈ {γ ∈ M | γ ≤ H}, E(γ)) ∩ E(H) = (⋃ γ ∈ M, E(γ)) ∩ E(H) := by
  refine (inter_subset_inter_left _ (biUnion_subset_biUnion_left (sep_subset M _))).antisymm ?_
  rintro e ⟨he, heH⟩
  obtain ⟨γ, hγ, hle, heγ⟩ := exists_mem_le_of_mem_biUnion_edgeSet hM hH hMH he heH
  exact ⟨mem_iUnion₂.mpr ⟨γ, ⟨hγ, hle⟩, heγ⟩, heH⟩

/-- Let each member of a family `M` of subgraphs of `G` be contained in `H` or disjoint from `H`.
Contracting in `H` the members of `M` inside `H` is isomorphic to the image of `H` in the
contraction of `G` by `M`. If `H` itself is a connected member of `M`, both are a bare vertex. -/
noncomputable def contractSubgraphBiUnionIso (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) :
    Iso (H.contract (⋃ γ ∈ {γ ∈ M | γ ≤ H}, E(γ))) (G.contractSubgraph (⋃ γ ∈ M, E(γ)) H) :=
  (contractIsoOfInterEq (biUnion_edgeSet_sep_inter_edgeSet hM hH hMH)).trans
    (contractSubgraphIso (isClosedSubgraph_restrict_biUnion_edgeSet hM hH hMH))

/-- The isomorphism sends the class of a vertex `x` in the contraction of `H` to its class in the
contraction of `G`. -/
-- `simp↓`: simp would otherwise first unfold membership in `{γ ∈ M | γ ≤ H}` inside the class.
@[simp↓]
theorem coe_contractSubgraphBiUnionIso_vertexEquiv_apply (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) (x : V(H)) :
    ((contractSubgraphBiUnionIso hM hH hMH).vertexEquiv ⟨H.contractVertex _ x,
      contractVertex_mem_vertexSet_iff.mpr x.property⟩ :
        Quot (G.restrict (⋃ γ ∈ M, E(γ))).Reachable) = G.contractVertex _ x := by
  have hF := biUnion_edgeSet_sep_inter_edgeSet hM hH hMH
  have hx : (contractIsoOfInterEq hF).vertexEquiv ⟨H.contractVertex _ x,
      contractVertex_mem_vertexSet_iff.mpr x.property⟩ =
        ⟨H.contractVertex _ x, contractVertex_mem_vertexSet_iff.mpr x.property⟩ :=
    Subtype.ext (coe_contractIsoOfInterEq_vertexEquiv_apply hF x)
  rw [contractSubgraphBiUnionIso, Iso.trans_vertexEquiv, Equiv.trans_apply, hx,
    coe_contractSubgraphIso_vertexEquiv_apply]

/-- The isomorphism from the contraction of `H` to the image of `H` keeps every edge. -/
@[simp]
theorem coe_contractSubgraphBiUnionIso_edgeEquiv_apply (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) (e : E(H.contract (⋃ γ ∈ {γ ∈ M | γ ≤ H}, E(γ)))) :
    ((contractSubgraphBiUnionIso hM hH hMH).edgeEquiv e : β) = e := by
  rw [contractSubgraphBiUnionIso, Iso.trans_edgeEquiv, Equiv.trans_apply,
    coe_contractSubgraphIso_edgeEquiv_apply, coe_contractIsoOfInterEq_edgeEquiv_apply]

/-- The inverse isomorphism sends the class of a vertex `x` of `H` in the contraction of `G` to its
class in the contraction of `H`. -/
@[simp]
theorem coe_contractSubgraphBiUnionIso_vertexEquiv_symm_apply (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) (x : V(H)) :
    ((contractSubgraphBiUnionIso hM hH hMH).vertexEquiv.symm
      ⟨G.contractVertex (⋃ γ ∈ M, E(γ)) x, (contractVertex_mem_vertexSet_contractSubgraph_iff
        (isClosedSubgraph_restrict_biUnion_edgeSet hM hH hMH)).mpr x.property⟩ :
          Quot (H.restrict (⋃ γ ∈ {γ ∈ M | γ ≤ H}, E(γ))).Reachable) = H.contractVertex _ x := by
  have hx : (contractSubgraphBiUnionIso hM hH hMH).vertexEquiv.symm
      ⟨G.contractVertex _ x, (contractVertex_mem_vertexSet_contractSubgraph_iff
        (isClosedSubgraph_restrict_biUnion_edgeSet hM hH hMH)).mpr x.property⟩ =
        ⟨H.contractVertex _ x, contractVertex_mem_vertexSet_iff.mpr x.property⟩ :=
    (Equiv.symm_apply_eq _).mpr
      (Subtype.ext (coe_contractSubgraphBiUnionIso_vertexEquiv_apply hM hH hMH x).symm)
  exact congrArg Subtype.val hx

/-- The inverse isomorphism from the image of `H` to the contraction of `H` keeps every edge. -/
@[simp]
theorem coe_contractSubgraphBiUnionIso_edgeEquiv_symm_apply (hM : M ⊆ Iic G) (hH : H ≤ G)
    (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) (e : E(G.contractSubgraph (⋃ γ ∈ M, E(γ)) H)) :
    ((contractSubgraphBiUnionIso hM hH hMH).edgeEquiv.symm e : β) = e := by
  rw [← coe_contractSubgraphBiUnionIso_edgeEquiv_apply hM hH hMH, Equiv.apply_symm_apply]

/-! ### Nested families of subgraphs -/

/-- Contracting the members of `M` and then the images of the members of `N` outside `M` contracts
the members of `N`, when the edges of `M` lie among the edges of `N`. -/
theorem biUnion_edgeSet_union_contractSubgraph (G : Graph α β)
    (h : (⋃ γ ∈ M, E(γ)) ⊆ ⋃ δ ∈ N, E(δ)) :
    (⋃ γ ∈ M, E(γ)) ∪ ⋃ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M), E(κ) =
      ⋃ δ ∈ N, E(δ) := by
  rw [biUnion_image]
  simp only [edgeSet_contractSubgraph]
  ext e
  simp only [mem_union, mem_iUnion, mem_sdiff, exists_prop]
  constructor
  · rintro (⟨γ, hγ, he⟩ | ⟨δ, hδ, he, -⟩)
    · obtain ⟨δ, hδ, he⟩ := mem_iUnion₂.mp (h (mem_iUnion₂.mpr ⟨γ, hγ, he⟩))
      exact ⟨δ, hδ, he⟩
    · exact ⟨δ, hδ.1, he⟩
  · rintro ⟨δ, hδ, he⟩
    by_cases h : ∃ γ ∈ M, e ∈ E(γ)
    · exact .inl h
    · exact .inr ⟨δ, ⟨hδ, fun hM => h ⟨δ, hM, he⟩⟩, he, h⟩

/-- Contracting a family `M` and then the images of the members of a family `N` outside `M` is
isomorphic to contracting `N`, when the edges of `M` lie among the edges of `N`. -/
def contractContractSubgraphIso (G : Graph α β) (h : (⋃ γ ∈ M, E(γ)) ⊆ ⋃ δ ∈ N, E(δ)) :
    Iso ((G.contract (⋃ γ ∈ M, E(γ))).contract
        (⋃ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M), E(κ)))
      (G.contract (⋃ δ ∈ N, E(δ))) :=
  G.contractContractIso (biUnion_edgeSet_union_contractSubgraph G h)

/-- The isomorphism sends the class of a vertex `x` after the two contractions to its class after
the contraction of `N`. -/
@[simp]
theorem coe_contractContractSubgraphIso_vertexEquiv_apply (h : (⋃ γ ∈ M, E(γ)) ⊆ ⋃ δ ∈ N, E(δ))
    (x : V(G)) :
    ((G.contractContractSubgraphIso h).vertexEquiv
      ⟨(G.contract _).contractVertex _ (G.contractVertex _ x),
        contractVertex_mem_vertexSet_iff.mpr (contractVertex_mem_vertexSet_iff.mpr x.property)⟩ :
          Quot (G.restrict (⋃ δ ∈ N, E(δ))).Reachable) = G.contractVertex _ x := by
  rw [contractContractSubgraphIso, coe_contractContractIso_vertexEquiv,
    contractContractEquiv_contractVertex]

/-- The isomorphism from the iterated contraction to the contraction of `N` keeps every edge. -/
@[simp]
theorem coe_contractContractSubgraphIso_edgeEquiv_apply (h : (⋃ γ ∈ M, E(γ)) ⊆ ⋃ δ ∈ N, E(δ))
    (e : E((G.contract (⋃ γ ∈ M, E(γ))).contract
      (⋃ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M), E(κ)))) :
    ((G.contractContractSubgraphIso h).edgeEquiv e : β) = e :=
  coe_contractContractIso_edgeEquiv _ e

/-- The inverse isomorphism sends the class of a vertex `x` after the contraction of `N` to its
class after the two contractions. -/
@[simp]
theorem coe_contractContractSubgraphIso_vertexEquiv_symm_apply (h : (⋃ γ ∈ M, E(γ)) ⊆ ⋃ δ ∈ N, E(δ))
    (x : V(G)) :
    ((G.contractContractSubgraphIso h).vertexEquiv.symm ⟨G.contractVertex _ x,
      contractVertex_mem_vertexSet_iff.mpr x.property⟩ :
        Quot ((G.contract (⋃ γ ∈ M, E(γ))).restrict
          (⋃ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M), E(κ))).Reachable) =
      (G.contract _).contractVertex _ (G.contractVertex _ x) := by
  rw [contractContractSubgraphIso, coe_contractContractIso_vertexEquiv_symm,
    contractContractEquiv_symm_contractVertex]

/-- The inverse isomorphism from the contraction of `N` to the iterated contraction keeps every
edge. -/
@[simp]
theorem coe_contractContractSubgraphIso_edgeEquiv_symm_apply (h : (⋃ γ ∈ M, E(γ)) ⊆ ⋃ δ ∈ N, E(δ))
    (e : E(G.contract (⋃ δ ∈ N, E(δ)))) :
    ((G.contractContractSubgraphIso h).edgeEquiv.symm e : β) = e :=
  coe_contractContractIso_edgeEquiv_symm _ e

/-- Let `M` and `N` be families of pairwise disjoint subgraphs of `G` such that every member of `M`
is nonempty and lies in a member of `N`. Then `N` consists of the preimages of the images of its
members outside `M`, together with the members of `M` that lie in none of these preimages. -/
theorem image_contractPreimage_image_contractSubgraph_union (hN : N ⊆ Iic G)
    (hMdisj : M.PairwiseDisjoint id) (hNdisj : N.PairwiseDisjoint id) (hbot : ∀ γ ∈ M, γ ≠ ⊥)
    (hMN : ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ) :
    G.contractPreimage (⋃ γ ∈ M, E(γ)) '' (G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M)) ∪
      {γ ∈ M | ∀ κ ∈ G.contractSubgraph (⋃ γ ∈ M, E(γ)) '' (N \ M),
        ¬ γ ≤ G.contractPreimage (⋃ γ ∈ M, E(γ)) κ} = N := by
  have hM : M ⊆ Iic G := fun γ hγ => by
    obtain ⟨δ, hδ, hle⟩ := hMN γ hγ
    exact hle.trans (hN hδ)
  have hpre {δ} (hδ : δ ∈ N) : G.contractPreimage (⋃ γ ∈ M, E(γ))
      (G.contractSubgraph (⋃ γ ∈ M, E(γ)) δ) = δ :=
    contractPreimage_contractSubgraph (hN hδ) <| isClosedSubgraph_restrict_biUnion_edgeSet hM
      (hN hδ) fun γ hγ => hNdisj.le_or_disjoint_of_exists_le (hMN γ hγ) hδ
  ext δ
  constructor
  · rintro (⟨_, ⟨δ, hδ, rfl⟩, rfl⟩ | ⟨hδ, hnot⟩)
    · exact (hpre hδ.1).symm ▸ hδ.1
    · -- A member `δ` of `M` in no member of `N` outside `M` equals the member of `N` above it.
      obtain ⟨δ', hδ', hle⟩ := hMN δ hδ
      by_cases hM' : δ' ∈ M
      · exact hMdisj.eq_of_le hδ hM' (hbot δ hδ) hle ▸ hδ'
      · exact (hnot _ ⟨δ', ⟨hδ', hM'⟩, rfl⟩ ((hpre hδ').symm ▸ hle)).elim
  · intro hδ
    by_cases hδM : δ ∈ M
    · refine .inr ⟨hδM, ?_⟩
      rintro _ ⟨δ', hδ', rfl⟩ hle
      rw [hpre hδ'.1] at hle
      exact hδ'.2 (hNdisj.eq_of_le hδ hδ'.1 (hbot δ hδM) hle ▸ hδM)
    · exact .inl ⟨_, ⟨δ, ⟨hδ, hδM⟩, rfl⟩, hpre hδ⟩

/-- Let `K` be a family of subgraphs of a contraction of `G` whose preimages are not in `M`. Then
`K` consists of the images of the graphs outside `M` in the family of the preimages of `K` and the
members of `M` that lie in none of them. -/
theorem image_contractSubgraph_image_contractPreimage_union_sdiff
    {K : Set (Graph (Quot (G.restrict F).Reachable) β)} (hK : K ⊆ Iic (G.contract F))
    (hKM : ∀ κ ∈ K, G.contractPreimage F κ ∉ M) :
    G.contractSubgraph F '' ((G.contractPreimage F '' K ∪
      {γ ∈ M | ∀ κ ∈ K, ¬ γ ≤ G.contractPreimage F κ}) \ M) = K := by
  ext κ
  constructor
  · rintro ⟨_, ⟨⟨κ, hκ, rfl⟩ | ⟨hγ, -⟩, hnot⟩, rfl⟩
    · rwa [contractSubgraph_contractPreimage (hK hκ)]
    · exact (hnot hγ).elim
  · exact fun hκ => ⟨_, ⟨.inl ⟨κ, hκ, rfl⟩, hKM κ hκ⟩, contractSubgraph_contractPreimage (hK hκ)⟩

end Family

end Graph
