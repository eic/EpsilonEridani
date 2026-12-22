/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.LoopNumber
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superficial degree of divergence

For a scalar graph with internal propagators of powers `ν e`, the superficial degree
of divergence is `d * L - 2 * ∑ ν e`: each independent loop integration contributes
`d` powers of momentum and each propagator contributes `-2 * ν e`.
A polynomial numerator homogeneous of degree `n` in the scaled momenta adds `n`
to this exponent.

For fixed propagator powers and numerator degree, the expression is independent of the
external legs. The same definition therefore applies to subgraphs and contracted graphs.
Its additivity under contraction separates the overall power counting from that of the
subgraph, which is essential in the classification of ultraviolet subdivergences.

## References

* S. Weinberg, *High-energy behavior in quantum field theory*, Phys. Rev. 118 (1960), 838.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), ch. 5.
-/

public section

open Set Graph
open scoped BigOperators

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β : Type*} {G H : Graph α β} {d : ℝ} {ν : β → ℝ} {n : ℕ}

/-- The superficial degree of divergence for propagator powers `ν` and numerator degree `n`
in the scaled momenta. The scalar case has `n = 0`. Allowing real `d` permits varying the
dimension in the power-counting inequalities. The power-counting interpretation is for
finite vertex and edge sets. -/
noncomputable def superficialDegree (d : ℝ) (G : Graph α β) (ν : β → ℝ) (n : ℕ := 0) : ℝ :=
  d * G.loopNumber - 2 * (∑ᶠ e ∈ E(G), ν e) + n

theorem superficialDegree_def (d : ℝ) (G : Graph α β) (ν : β → ℝ) (n : ℕ) :
    superficialDegree d G ν n = d * G.loopNumber - 2 * (∑ᶠ e ∈ E(G), ν e) + n := (rfl)

/-- For a finite edge set, the degree is expressed by the finite sum of propagator powers. -/
theorem superficialDegree_eq_sum [Fintype E(G)] :
    superficialDegree d G ν n = d * G.loopNumber - 2 * ∑ e : E(G), ν e + n := by
  rw [superficialDegree_def, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

/-- A numerator of degree `n` increases the zero-numerator degree by `n`. -/
theorem superficialDegree_eq_superficialDegree_zero_add :
    superficialDegree d G ν n = superficialDegree d G ν 0 + n := by
  simp [superficialDegree_def]

/-- Only the powers of actual internal edges matter. -/
theorem superficialDegree_congr (hν : Set.EqOn ν ν' E(G)) :
    superficialDegree d G ν n = superficialDegree d G ν' n := by
  rw [superficialDegree_def, superficialDegree_def, finsum_mem_congr rfl hν]

/-- The degree at unit propagator powers, in any dimension. -/
@[simp]
theorem superficialDegree_one :
    superficialDegree d G (fun _ => 1) n = d * G.loopNumber - 2 * E(G).ncard + n := by
  rw [superficialDegree_def, Set.finsum_mem_const, nsmul_one]

/-- Without internal lines, only the numerator contributes to the degree. -/
@[simp]
theorem superficialDegree_noEdge (X : Set α) :
    superficialDegree d (Graph.noEdge X β) ν n = n := by
  simp [superficialDegree_def]

/-- The degree of a collection of self-loops at one vertex. -/
@[simp]
theorem superficialDegree_bouquet (x : α) (F : Set β) :
    superficialDegree d (Graph.bouquet x F) ν n = d * F.ncard - 2 * (∑ᶠ e ∈ F, ν e) + n := by
  simp [superficialDegree_def]

/-- The degree of a bundle of parallel propagators between distinct vertices. -/
@[simp]
theorem superficialDegree_banana {x y : α} (hxy : x ≠ y) (F : Set β) :
    superficialDegree d (Graph.banana x y F) ν n =
      d * ((F.ncard - 1 : ℕ) : ℝ) - 2 * (∑ᶠ e ∈ F, ν e) + n := by
  simp [superficialDegree_def, hxy]

/-- Contracting an edge set partitions the degree between the spanning restriction and
the contracted graph. The surviving propagators retain their powers.
For numerator power counting, the identity applies when the numerator degrees add. -/
theorem superficialDegree_restrict_add_contract (G : Graph α β) [Finite E(G)] (F : Set β)
    (n₁ n₂ : ℕ) :
    superficialDegree d (G.restrict F) ν n₁ + superficialDegree d (G.contract F) ν n₂ =
      superficialDegree d G ν (n₁ + n₂) := by
  have hL := G.loopNumber_restrict_add_contract F
  have hL' := congrArg (fun n : ℕ => (n : ℝ)) hL
  push_cast at hL'
  have hν := finsum_mem_inter_add_sdiff (f := ν) F (Set.toFinite E(G))
  rw [superficialDegree_def, superficialDegree_def, superficialDegree_def,
    Graph.edgeSet_restrict, Graph.edgeSet_contract]
  push_cast
  linarith only [congrArg (d * ·) hL', hν]

/-- The degree is additive under contraction of an arbitrary subgraph, even when the subgraph
is disconnected or omits vertices of its ambient graph, with additive numerator degrees. -/
theorem superficialDegree_add_contract [Finite V(G)] [Finite E(G)] (hle : H ≤ G)
    (n₁ n₂ : ℕ) :
    superficialDegree d H ν n₁ + superficialDegree d (G.contract E(H)) ν n₂ =
      superficialDegree d G ν (n₁ + n₂) := by
  have hL := congrArg (fun n : ℕ => (n : ℝ)) (G.loopNumber_add_contract hle)
  push_cast at hL
  have hν := finsum_mem_add_sdiff (f := ν) hle.edgeSet_mono (Set.toFinite E(G))
  rw [superficialDegree_def, superficialDegree_def, superficialDegree_def,
    Graph.edgeSet_contract]
  push_cast
  linarith only [congrArg (d * ·) hL, hν]

/-- Relabelling the graph preserves the superficial degree when propagator powers are
transported along the edge equivalence. -/
theorem _root_.Graph.Iso.superficialDegree_eq {α' β' : Type*} {K : Graph α' β'} {ν' : β' → ℝ}
    (f : Graph.Iso G K) (hν : ∀ e : E(G), ν e = ν' (f.edgeEquiv e)) :
    superficialDegree d K ν' n = superficialDegree d G ν n := by
  have hs : (∑ᶠ e ∈ E(G), ν e) = ∑ᶠ e ∈ E(K), ν' e := by
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem]
    exact finsum_eq_of_bijective f.edgeEquiv f.edgeEquiv.bijective hν
  rw [superficialDegree_def, superficialDegree_def, f.loopNumber_eq, ← hs]

/-- The degree of the disjoint union of two finite graphs is the sum of their degrees,
with additive numerator degrees. -/
theorem superficialDegree_union_of_disjoint
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H)) (hV : Disjoint V(G) V(H)) (n₁ n₂ : ℕ) :
    superficialDegree d (Compatible.of_disjoint_edgeSet hE).union ν (n₁ + n₂) =
      superficialDegree d G ν n₁ + superficialDegree d H ν n₂ := by
  simp only [superficialDegree_def, Compatible.edgeSet_union, loopNumber_union_of_disjoint hE hV,
    Nat.cast_add, finsum_mem_union hE (Set.toFinite E(G)) (Set.toFinite E(H))]
  ring

/-- Two graphs glued at a single vertex have additive degree of divergence
when their numerator degrees add. -/
theorem superficialDegree_union_of_inter_vertexSet_eq_singleton
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H))
    {x : α} (hV : V(G) ∩ V(H) = {x}) (n₁ n₂ : ℕ) :
    superficialDegree d (Compatible.of_disjoint_edgeSet hE).union ν (n₁ + n₂) =
      superficialDegree d G ν n₁ + superficialDegree d H ν n₂ := by
  simp only [superficialDegree_def, Compatible.edgeSet_union,
    loopNumber_union_of_inter_vertexSet_eq_singleton hE hV,
    Nat.cast_add, finsum_mem_union hE (Set.toFinite E(G)) (Set.toFinite E(H))]
  ring

/-- In four-dimensional scalar power counting with unit propagator powers and no numerator,
the degree is four times the component count minus the external-leg count once the quartic
incidence identity `4 * |V| = 2 * |E| + legs` holds (using natural cardinalities). -/
theorem superficialDegree_four_of_quartic [Finite E(G)]
    (legs : ℕ) (hvalence : 4 * V(G).ncard = 2 * E(G).ncard + legs) :
    superficialDegree 4 G (fun _ => 1) = 4 * (G.componentCount : ℝ) - legs := by
  have hL := congrArg (fun n : ℕ => (n : ℝ))
    G.loopNumber_add_ncard_vertexSet
  have hv := congrArg (fun n : ℕ => (n : ℝ)) hvalence
  push_cast at hL hv
  rw [superficialDegree_one, Nat.cast_zero, add_zero]
  linarith

/-- For a connected graph satisfying the quartic incidence identity, the four-dimensional
scalar degree is four minus the external-leg count. -/
theorem superficialDegree_four_of_quartic_of_connected [Finite E(G)] (hG : G.Connected)
    (legs : ℕ) (hvalence : 4 * V(G).ncard = 2 * E(G).ncard + legs) :
    superficialDegree 4 G (fun _ => 1) = 4 - (legs : ℝ) := by
  rw [superficialDegree_four_of_quartic legs hvalence, componentCount_eq_one_iff.mpr hG,
    Nat.cast_one, mul_one]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
