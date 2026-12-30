/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Contraction
import Mathlib.Data.Rat.BigOperators

/-!
# The degree of divergence of a labelled cograph

Let `K` be a connected subgraph of a labelled Feynman graph `G`, and let `G / K` be the
contraction in which `K` is replaced by a vertex carrying the boundary fields of `K` and `D`
derivatives. The momentum power of the vertices of `K` belongs to `K`, and the replacement vertex
contributes `D`, so the superficial degrees satisfy

  `ω(K) + ω(G / K) = ω(G) + D`.

A replacement vertex without derivatives gives the additive law `ω(G) = ω(K) + ω(G / K)`. A
counterterm vertex with `D = ω(K)` derivatives gives a cograph of the same degree as `G`. The degree
law holds for any labelling and any propagator powers.

The remaining results relate degrees to coupling dimensions and need two assumptions: the fields
incident to each vertex of `G` are those of its interaction type
(`GraphLabeling.IsVertexCompatible`), and the propagator powers agree with the canonical dimensions
of the fields at the line ends (`GraphLabeling.HasPropagatorPowers`). Then the dimension of the
coupling at the replacement vertex is `ω(K) - D`, increased by the total coupling dimension of the
vertices of `K`. If the theory is renormalizable, it therefore stays so when it is enlarged by a
replacement vertex with `D ≤ ω(K)` derivatives. In a strictly renormalizable theory the couplings
of `K` are dimensionless. The enlarged theory is then renormalizable exactly when `D ≤ ω(K)`, and
strictly renormalizable exactly when `D = ω(K)`.

## Main statements

* `GraphLabeling.superficialDegree_subgraph_add_contract`: the degree law for the contraction of a
  connected subgraph, for any labelling and any propagator powers.

For a vertex-compatible labelling whose propagator powers match the field dimensions:

* `GraphLabeling.IsVertexCompatible.couplingDim_boundaryFields`: the dimension of the coupling at
  the replacement vertex.
* `GraphLabeling.IsVertexCompatible.isRenormalizable_insert_boundaryFields`: a renormalizable
  theory stays renormalizable when enlarged by a vertex with at most `ω(K)` derivatives.
* `GraphLabeling.IsVertexCompatible.isRenormalizable_insert_boundaryFields_iff` and
  `GraphLabeling.IsVertexCompatible.isStrictlyRenormalizable_insert_boundaryFields_iff`: for a
  strictly renormalizable theory, the derivative counts for which the enlarged theory is
  renormalizable or strictly renormalizable.

## References

* J. C. Collins, *Renormalization*, Cambridge University Press (1984), ch. 5.
* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2.
-/

public section

open Graph
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling

open FeynmanIntegrals

variable {F α β L : Type*} {T : TheoryDatum F} {G K : Graph α β}
variable (g : GraphLabeling T G L) (attach : L → V(G)) {S : Finset (VertexType F)}
variable [Fintype E(G)] [Fintype L] [Fintype V(K)]

section Degree

variable [Fintype V(G)] [Fintype V(G.contract E(K))]

/-- Contracting a connected subgraph exchanges the vertex types on the subgraph for the
replacement type, in the product of any weight of the vertex types. -/
@[to_additive /-- Contracting a connected subgraph exchanges the vertex types on the subgraph for
the replacement type, in the sum of any weight of the vertex types. -/]
theorem prod_vertexType_contract_mul_prod_subgraph {M : Type*} [CommMonoid M]
    (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ) (hS : T.vertices ⊆ S)
    (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) (w : VertexType F → M) :
    (∏ v, w ((g.contract attach hK hc derivatives hS hr).vertexType v).val) *
        ∏ v : V(K), w (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val =
      w ⟨g.boundaryFields attach K, derivatives⟩ * ∏ v, w (g.vertexType v).val := by
  classical
  rw [prod_contract_mul_prod_subgraph hK hc (f := fun v => w (g.vertexType v).val)
    fun x hx => by rw [contract_vertexType_val, ite_eq_right hx],
    contract_vertexType_replacementVertex_val]

/-- **The degree law for a labelled contraction.** The degree of a connected subgraph and that of
its cograph add up to the degree of the graph, increased by the number of derivatives at the
replacement vertex. The numerator degree of each graph is the derivative count of its vertices. -/
theorem superficialDegree_subgraph_add_contract (hK : K ≤ G) (hc : K.Connected)
    (derivatives : ℕ) (hS : T.vertices ⊆ S)
    (hr : ⟨g.boundaryFields attach K, derivatives⟩ ∈ S) (d : ℝ) (ν : β → ℝ) :
    superficialDegree d K ν
        (∑ v : V(K), (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val.derivatives) +
      superficialDegree d (G.contract E(K)) ν
        (∑ v, ((g.contract attach hK hc derivatives hS hr).vertexType v).val.derivatives) =
      superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) + derivatives := by
  rw [superficialDegree_add_contract hK, add_comm (∑ v : V(K), _),
    g.sum_vertexType_contract_add_sum_subgraph attach hK hc derivatives hS hr
      VertexType.derivatives,
    superficialDegree_eq_superficialDegree_zero_add,
    superficialDegree_eq_superficialDegree_zero_add (n := ∑ v, _)]
  push_cast
  ring

end Degree

variable {g attach} [Finite V(G)] [DecidableEq V(G)] {d : ℕ} {ν : β → ℝ}

/-- The coupling at the vertex that replaces a connected subgraph has the superficial degree of
the subgraph as its dimension, lowered by the derivatives at the vertex and increased by the
dimensions of the couplings in the subgraph. -/
theorem IsVertexCompatible.couplingDim_boundaryFields (h : g.IsVertexCompatible attach)
    (hν : g.HasPropagatorPowers d ν) (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ) :
    (T.couplingDim d ⟨g.boundaryFields attach K, derivatives⟩ : ℝ) =
      superficialDegree d K ν
          (∑ v : V(K), (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val.derivatives) -
        derivatives +
        ∑ v : V(K),
          (T.couplingDim d (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val : ℝ) := by
  classical
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite V(G.contract E(K))
  let _ := Fintype.ofFinite E(G.contract E(K))
  let r : VertexType F := ⟨g.boundaryFields attach K, derivatives⟩
  have hS : T.vertices ⊆ insert r T.vertices := Finset.subset_insert _ _
  have hr : r ∈ insert r T.vertices := Finset.mem_insert_self _ _
  have hdeg := g.superficialDegree_subgraph_add_contract attach hK hc derivatives hS hr d ν
  have hsum := g.sum_vertexType_contract_add_sum_subgraph attach hK hc derivatives hS hr
    fun v => (T.couplingDim d v : ℝ)
  rw [h.superficialDegree_eq_labelDegree_add d ν hν,
    (h.contract hK hc derivatives hS hr).superficialDegree_eq_labelDegree_add d ν
      (hν.contract attach hK hc derivatives hS hr), componentCount_contract] at hdeg
  rw [TheoryDatum.labelDegree_def, TheoryDatum.labelDegree_def, sum_map_vertexTypes,
    sum_map_vertexTypes, externalFields_contract] at hdeg
  simp only [TheoryDatum.couplingDim_with_vertices, Rat.cast_sub, Rat.cast_sum] at hdeg hsum
  linarith only [hdeg, hsum]

/-- Enlarging a renormalizable theory by the vertex that replaces a connected subgraph gives a
renormalizable theory if the vertex has at most as many derivatives as the superficial degree of
the subgraph. For a divergent subgraph the vertex without derivatives qualifies. -/
theorem IsVertexCompatible.isRenormalizable_insert_boundaryFields [DecidableEq F]
    (h : g.IsVertexCompatible attach) (hT : T.IsRenormalizable d)
    (hν : g.HasPropagatorPowers d ν) (hK : K ≤ G) (hc : K.Connected) {derivatives : ℕ}
    (hD : derivatives ≤ superficialDegree d K ν
      (∑ v : V(K), (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val.derivatives)) :
    ({ T with vertices := insert ⟨g.boundaryFields attach K, derivatives⟩ T.vertices } :
        TheoryDatum F).IsRenormalizable d := by
  refine (T.isRenormalizable_insert_iff d _).mpr ⟨?_, hT⟩
  rw [← Rat.cast_nonneg (K := ℝ), h.couplingDim_boundaryFields hν hK hc]
  exact add_nonneg (sub_nonneg.mpr hD) <| Finset.sum_nonneg fun v _ =>
    Rat.cast_nonneg.mpr ((T.isRenormalizable_iff d).mp hT _ (g.vertexType _).property)

/-- In a strictly renormalizable theory the coupling at the vertex that replaces a connected
subgraph has the superficial degree of the subgraph as its dimension, lowered by the derivatives
at the vertex. -/
theorem IsVertexCompatible.couplingDim_boundaryFields_of_isStrictlyRenormalizable
    (h : g.IsVertexCompatible attach) (hT : T.IsStrictlyRenormalizable d)
    (hν : g.HasPropagatorPowers d ν) (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ) :
    (T.couplingDim d ⟨g.boundaryFields attach K, derivatives⟩ : ℝ) =
      superficialDegree d K ν
          (∑ v : V(K), (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val.derivatives) -
        derivatives := by
  rw [h.couplingDim_boundaryFields hν hK hc, add_eq_left]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [(T.isStrictlyRenormalizable_iff d).mp hT _ (g.vertexType _).property, Rat.cast_zero]

/-- Enlarging a strictly renormalizable theory by the vertex that replaces a connected subgraph
gives a renormalizable theory exactly when the vertex has at most as many derivatives as the
superficial degree of the subgraph. -/
theorem IsVertexCompatible.isRenormalizable_insert_boundaryFields_iff [DecidableEq F]
    (h : g.IsVertexCompatible attach) (hT : T.IsStrictlyRenormalizable d)
    (hν : g.HasPropagatorPowers d ν) (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ) :
    ({ T with vertices := insert ⟨g.boundaryFields attach K, derivatives⟩ T.vertices } :
        TheoryDatum F).IsRenormalizable d ↔
      derivatives ≤ superficialDegree d K ν
        (∑ v : V(K), (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val.derivatives) := by
  rw [T.isRenormalizable_insert_iff, and_iff_left hT.isRenormalizable,
    ← Rat.cast_nonneg (K := ℝ),
    h.couplingDim_boundaryFields_of_isStrictlyRenormalizable hT hν hK hc, sub_nonneg]

/-- Enlarging a strictly renormalizable theory by the vertex that replaces a connected subgraph
gives a strictly renormalizable theory exactly when the vertex has as many derivatives as the
superficial degree of the subgraph. -/
theorem IsVertexCompatible.isStrictlyRenormalizable_insert_boundaryFields_iff [DecidableEq F]
    (h : g.IsVertexCompatible attach) (hT : T.IsStrictlyRenormalizable d)
    (hν : g.HasPropagatorPowers d ν) (hK : K ≤ G) (hc : K.Connected) (derivatives : ℕ) :
    ({ T with vertices := insert ⟨g.boundaryFields attach K, derivatives⟩ T.vertices } :
        TheoryDatum F).IsStrictlyRenormalizable d ↔
      superficialDegree d K ν
        (∑ v : V(K), (g.vertexType (Set.inclusion hK.vertexSet_mono v)).val.derivatives) =
          derivatives := by
  rw [T.isStrictlyRenormalizable_insert_iff, and_iff_left hT, ← Rat.cast_eq_zero (α := ℝ),
    h.couplingDim_boundaryFields_of_isStrictlyRenormalizable hT hν hK hc, sub_eq_zero]

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
