/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.Contract.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Cochains
import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Orientations and exact cochains of a contraction

An orientation of a multigraph induces one on the contraction of a set `F` of edges: every surviving
edge keeps its direction, and its ends are sent to their classes. A potential on the vertices of the
contraction is the same as a potential on the original vertices whose differential vanishes on `F`.
Therefore a cochain that vanishes on `F` is exact on the original graph if and only if its
restriction to the surviving edges is exact on the contraction.

## Main definitions

* `Graph.Orientation.contract`: the orientation induced on a contraction.

## Main results

* `Graph.Orientation.exists_comp_contractVertexMap_eq_iff`: the potentials that descend to the
  contraction.
* `Graph.Orientation.comp_contractEdgeEmbedding_mem_exactCochains_iff`: exactness on the contraction
  is exactness on the original graph.
-/

public section

namespace Graph.Orientation

variable {α β A : Type*} {G : Graph α β} (o : G.Orientation) (F : Set β)

/-- The orientation of a contraction in which every surviving edge keeps its direction. -/
def contract : (G.contract F).Orientation where
  tail e := G.contractVertexMap F (o.tail (G.contractEdgeEmbedding F e))
  head e := G.contractVertexMap F (o.head (G.contractEdgeEmbedding F e))
  isLink e := by
    simpa using (o.isLink (G.contractEdgeEmbedding F e)).contract
      (G.contractEdgeEmbedding_notMem F e)

@[simp]
theorem contract_tail (e : E(G.contract F)) :
    (o.contract F).tail e = G.contractVertexMap F (o.tail (G.contractEdgeEmbedding F e)) :=
  (rfl)

@[simp]
theorem contract_head (e : E(G.contract F)) :
    (o.contract F).head e = G.contractVertexMap F (o.head (G.contractEdgeEmbedding F e)) :=
  (rfl)

variable [AddCommGroup A]

/-- The differential of a potential on the contraction is the differential of its pullback to the
original vertices, restricted to the surviving edges. -/
theorem edgeDifferential_contract (f : V(G.contract F) → A) :
    edgeDifferential (o.contract F).tail (o.contract F).head f =
      edgeDifferential o.tail o.head (f ∘ G.contractVertexMap F) ∘ G.contractEdgeEmbedding F := by
  ext e
  simp

variable {F}

/-- A vertex potential descends to the contraction exactly when its differential vanishes on every
contracted edge. -/
theorem exists_comp_contractVertexMap_eq_iff {f : V(G) → A} :
    (∃ g : V(G.contract F) → A, g ∘ G.contractVertexMap F = f) ↔
      ∀ e : E(G), e.val ∈ F → edgeDifferential o.tail o.head f e = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ e he
    have h : G.contractVertexMap F (o.tail e) = G.contractVertexMap F (o.head e) :=
      Subtype.ext (by simpa using (o.isLink e).contractVertex_eq he)
    simp [h]
  · intro h
    have hF : G.restrict F ≤ G := restrict_le
    have hd : edgeDifferential (o.restrict hF).tail (o.restrict hF).head
        (f ∘ Set.inclusion hF.vertexSet_mono) = 0 := by
      ext e
      have he : e.val ∈ E(G) ∧ e.val ∈ F := by simpa using e.property
      have ht : Set.inclusion hF.vertexSet_mono ((o.restrict hF).tail e) =
          o.tail ⟨e.val, he.1⟩ := Subtype.ext (o.coe_restrict_tail hF e)
      have hh : Set.inclusion hF.vertexSet_mono ((o.restrict hF).head e) =
          o.head ⟨e.val, he.1⟩ := Subtype.ext (o.coe_restrict_head hF e)
      simpa [ht, hh] using h ⟨e.val, he.1⟩ he.2
    have hf : Function.FactorsThrough f (G.contractVertexMap F) := fun x y hxy =>
      (edgeDifferential_eq_zero_iff _ _).mp hd ⟨x, x.property⟩ ⟨y, y.property⟩
        ((G.contractVertexMap_eq_iff F x y).mp hxy)
    exact ⟨Function.extend (G.contractVertexMap F) f 0, funext fun x => hf.extend_apply 0 x⟩

/-- A cochain that vanishes on the contracted edges is exact on the original graph if and only if
its restriction to the surviving edges is exact on the contraction. -/
theorem comp_contractEdgeEmbedding_mem_exactCochains_iff (R : Type*) [Semiring R] [Module R A]
    {c : E(G) → A} (hc : ∀ e : E(G), e.val ∈ F → c e = 0) :
    c ∘ G.contractEdgeEmbedding F ∈ exactCochains R (o.contract F).tail (o.contract F).head ↔
      c ∈ exactCochains R o.tail o.head := by
  simp only [mem_exactCochains_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ G.contractVertexMap F, funext fun e => ?_⟩
    by_cases he : e.val ∈ F
    · rw [hc e he]
      exact o.exists_comp_contractVertexMap_eq_iff.mp ⟨g, rfl⟩ e he
    · obtain ⟨d, rfl⟩ := (G.mem_range_contractEdgeEmbedding F e).mpr he
      rw [edgeDifferential_contract] at hg
      exact congrFun hg d
  · rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := o.exists_comp_contractVertexMap_eq_iff.mpr hc
    exact ⟨g, o.edgeDifferential_contract F g⟩

end Graph.Orientation
