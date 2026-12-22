/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.PowerCounting
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SuperficialDegree
public import TauCeti.Combinatorics.Graph.Orientation.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Labelled power counting

A choice of orientation permits labelling the two half-edges of every internal line of a
multigraph separately, including the two ends of a self-loop. External legs have their own
attachment map. Matching the incident fields at each vertex to its interaction type gives a
weighted handshake identity. Together with Euler's relation, this identifies the superficial
degree computed from momentum powers with the expression in terms of coupling and external
field dimensions.

The power-counting argument follows J. C. Collins, *Renormalization*, chapter 5. The propagator
powers in this argument are effective powers: for example, a Dirac propagator has power `1/2`
when its degree-one numerator is absorbed into the propagator's large-momentum degree.
-/

public section

open Graph Set Finset
open scoped BigOperators

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

open FeynmanIntegrals

/-- Labels for an oriented internal multigraph and a separate type of external legs.
The vertex types belong to the theory. The two end labels of an edge are independent,
allowing, for example, a quark and antiquark to be the ends of a Dirac propagator. -/
@[ext]
structure GraphLabeling {F α β : Type*} (T : TheoryDatum F) (G : Graph α β) (L : Type*) where
  /-- Orientation identifying the two ends of each internal line. -/
  orientation : G.Orientation
  /-- Interaction type at each actual vertex. -/
  vertexType : V(G) → ↥T.vertices
  /-- Field at the tail of each internal line. -/
  tailField : E(G) → F
  /-- Field at the head of each internal line. -/
  headField : E(G) → F
  /-- Field at each external leg. -/
  legField : L → F

namespace GraphLabeling

variable {F α β L : Type*} {T : TheoryDatum F} {G : Graph α β}
variable (g : GraphLabeling T G L)

/-- The multiset of fields on the external legs. -/
def externalFields [Fintype L] : Multiset F :=
  univ.val.map g.legField

theorem externalFields_def [Fintype L] :
    g.externalFields = univ.val.map g.legField := (rfl)

@[simp]
theorem mem_externalFields [Fintype L] {f : F} :
    f ∈ g.externalFields ↔ ∃ l, g.legField l = f := by
  simp [externalFields, Multiset.mem_map]

@[simp]
theorem card_externalFields [Fintype L] : g.externalFields.card = Fintype.card L := by
  simp [externalFields]

/-- Summing a weight over the external field multiset counts each leg separately. -/
@[simp]
theorem sum_map_externalFields [Fintype L] {M : Type*} [AddCommMonoid M] (w : F → M) :
    (g.externalFields.map w).sum = ∑ l, w (g.legField l) := by
  simp [externalFields, Multiset.map_map, Finset.sum_map_val]

/-- The multiset of interaction types, with one occurrence per actual vertex. -/
def vertexTypes [Fintype V(G)] : Multiset ↥T.vertices :=
  univ.val.map g.vertexType

theorem vertexTypes_def [Fintype V(G)] :
    g.vertexTypes = univ.val.map g.vertexType := (rfl)

@[simp]
theorem mem_vertexTypes [Fintype V(G)] {t : ↥T.vertices} :
    t ∈ g.vertexTypes ↔ ∃ v, g.vertexType v = t := by
  simp [vertexTypes, Multiset.mem_map]

@[simp]
theorem card_vertexTypes [Fintype V(G)] : g.vertexTypes.card = V(G).ncard := by
  simp [vertexTypes]

/-- Summing over the vertex type multiset counts every occurrence of an interaction. -/
@[simp]
theorem sum_map_vertexTypes [Fintype V(G)] {M : Type*} [AddCommMonoid M]
    (w : ↥T.vertices → M) :
    (g.vertexTypes.map w).sum = ∑ v, w (g.vertexType v) := by
  simp [vertexTypes, Multiset.map_map, Finset.sum_map_val]

/-- The effective power of each propagator agrees with the canonical dimensions of its
end fields. In momentum space the large-momentum degree of that propagator is `-2 * ν e`.
The condition involves only actual internal edges. -/
def HasPropagatorPowers (d : ℕ) (ν : β → ℝ) : Prop :=
  ∀ e : E(G), 2 * ν e = d - (T.fieldDim d (g.tailField e) : ℝ) -
    (T.fieldDim d (g.headField e) : ℝ)

theorem hasPropagatorPowers_iff (d : ℕ) (ν : β → ℝ) :
    g.HasPropagatorPowers d ν ↔ ∀ e : E(G),
      2 * ν e = d - (T.fieldDim d (g.tailField e) : ℝ) -
        (T.fieldDim d (g.headField e) : ℝ) := Iff.rfl

variable [DecidableEq V(G)]

/-- The incident field multiset at a vertex. The two ends of a self-loop contribute two
occurrences, and an external leg contributes once at its attachment vertex. -/
def incidentFields [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) : Multiset F :=
  ((univ.filter fun e => g.orientation.tail e = v).val.map g.tailField) +
    ((univ.filter fun e => g.orientation.head e = v).val.map g.headField) +
    ((univ.filter fun l => attach l = v).val.map g.legField)

theorem incidentFields_def [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) :
    g.incidentFields attach v =
      ((univ.filter fun e => g.orientation.tail e = v).val.map g.tailField) +
      ((univ.filter fun e => g.orientation.head e = v).val.map g.headField) +
      ((univ.filter fun l => attach l = v).val.map g.legField) := (rfl)

@[simp]
theorem mem_incidentFields [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) {f : F} :
    f ∈ g.incidentFields attach v ↔
      (∃ e, g.orientation.tail e = v ∧ g.tailField e = f) ∨
      (∃ e, g.orientation.head e = v ∧ g.headField e = f) ∨
      (∃ l, attach l = v ∧ g.legField l = f) := by
  simp [incidentFields_def, Multiset.mem_map, or_assoc]

/-- Vertex compatibility requires that the incident fields, with multiplicity, are
precisely the fields of the chosen interaction type at every vertex. -/
def IsVertexCompatible [Fintype E(G)] [Fintype L] (attach : L → V(G)) : Prop :=
  ∀ v, (g.vertexType v).val.fields = g.incidentFields attach v

theorem isVertexCompatible_iff [Fintype E(G)] [Fintype L] (attach : L → V(G)) :
    g.IsVertexCompatible attach ↔ ∀ v, (g.vertexType v).val.fields = g.incidentFields attach v :=
  Iff.rfl

variable [Fintype V(G)] [Fintype E(G)] [Fintype L]
variable {g} {attach : L → V(G)}

/-- The weighted handshake identity. Summing any additive weight over the vertex field
multisets counts each internal half-edge once and each external leg once. -/
theorem IsVertexCompatible.sum_map_fields {M : Type*} [AddCommMonoid M]
    (h : g.IsVertexCompatible attach) (w : F → M) :
    (∑ v, ((g.vertexType v).val.fields.map w).sum) =
      (∑ e, (w (g.tailField e) + w (g.headField e))) + ∑ l, w (g.legField l) := by
  simp only [isVertexCompatible_iff] at h
  simp only [h, incidentFields_def, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Finset.sum_map_val, Finset.sum_add_distrib]
  rw [Finset.sum_fiberwise, Finset.sum_fiberwise, Finset.sum_fiberwise]

/-- The graph degree is the label degree with one extra contribution of `d` for each
connected component beyond the first. The correction also accounts for the empty graph.
The effective propagator power includes its own numerator, and the remaining numerator
power is the sum of the derivative counts of the interaction vertices. -/
theorem IsVertexCompatible.superficialDegree_eq_labelDegree_add (h : g.IsVertexCompatible attach)
    (d : ℕ) (ν : β → ℝ)
    (hν : g.HasPropagatorPowers d ν) :
    superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) =
      (T.labelDegree d g.externalFields g.vertexTypes : ℝ) + d * ((G.componentCount : ℝ) - 1) := by
  have hEuler := congrArg (fun n : ℕ => (n : ℝ)) G.loopNumber_add_ncard_vertexSet
  push_cast at hEuler
  have hFields := congrArg (fun q : ℚ => (q : ℝ)) (h.sum_map_fields (T.fieldDim d))
  push_cast at hFields
  simp only [Finset.sum_add_distrib] at hFields
  have hPowers := Finset.sum_congr (s₁ := (univ : Finset E(G))) rfl
    (fun e _ => (g.hasPropagatorPowers_iff d ν).mp hν e)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Set.fintypeCard_eq_ncard, ← Finset.mul_sum] at hPowers
  rw [superficialDegree_def, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    TheoryDatum.labelDegree_def, sum_map_externalFields, sum_map_vertexTypes]
  simp only [TheoryDatum.couplingDim_def]
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Set.fintypeCard_eq_ncard]
  linarith only [congrArg (d * · : ℝ → ℝ) hEuler, hFields, hPowers]

/-- In a connected graph, the superficial degree is the space-time dimension minus the
sum of the external field dimensions and the sum of the vertex coupling dimensions. -/
theorem IsVertexCompatible.superficialDegree_eq_labelDegree (h : g.IsVertexCompatible attach)
    (hG : G.Connected) (d : ℕ) (ν : β → ℝ)
    (hν : g.HasPropagatorPowers d ν) :
    superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) =
      (T.labelDegree d g.externalFields g.vertexTypes : ℝ) := by
  simp [h.superficialDegree_eq_labelDegree_add d ν hν, componentCount_eq_one_iff.mpr hG]

/-- Every superficially divergent connected graph has an external field multiset allowed
by the theory's power counting. -/
theorem IsVertexCompatible.externalFields_mem_renormalizationStructures
    (h : g.IsVertexCompatible attach)
    (hG : G.Connected) (d : ℕ) (ν : β → ℝ)
    (hν : g.HasPropagatorPowers d ν)
    (hω : 0 ≤ superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives)) :
    g.externalFields ∈ T.renormalizationStructures d := by
  rw [h.superficialDegree_eq_labelDegree hG d ν hν] at hω
  exact T.mem_renormalizationStructures_iff.mpr ⟨g.vertexTypes, by exact_mod_cast hω⟩

/-- In a renormalizable theory, the external field dimensions provide a bound on the
superficial degree independent of loop number. -/
theorem IsVertexCompatible.superficialDegree_le_of_isRenormalizable
    (h : g.IsVertexCompatible attach)
    (hG : G.Connected) {d : ℕ} (hT : T.IsRenormalizable d) (ν : β → ℝ)
    (hν : g.HasPropagatorPowers d ν) :
    superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) ≤
      ((d : ℚ) - (g.externalFields.map (T.fieldDim d)).sum : ℚ) := by
  rw [h.superficialDegree_eq_labelDegree hG d ν hν]
  exact_mod_cast hT.labelDegree_le g.externalFields g.vertexTypes

/-- In a strictly renormalizable theory, the superficial degree of a connected graph
is determined entirely by its external field dimensions. -/
theorem IsVertexCompatible.superficialDegree_eq_of_isStrictlyRenormalizable
    (h : g.IsVertexCompatible attach) (hG : G.Connected) {d : ℕ}
    (hT : T.IsStrictlyRenormalizable d) (ν : β → ℝ)
    (hν : g.HasPropagatorPowers d ν) :
    superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) =
      ((d : ℚ) - (g.externalFields.map (T.fieldDim d)).sum : ℚ) := by
  rw [h.superficialDegree_eq_labelDegree hG d ν hν, hT.labelDegree_eq]

/-- The external-leg test for superficial divergence is exact in a strictly renormalizable
theory. This identifies the power-counting condition for renormalization parts. -/
theorem IsVertexCompatible.superficialDegree_nonneg_iff_of_isStrictlyRenormalizable
    (h : g.IsVertexCompatible attach) (hG : G.Connected) {d : ℕ}
    (hT : T.IsStrictlyRenormalizable d) (ν : β → ℝ) (hν : g.HasPropagatorPowers d ν) :
    0 ≤ superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) ↔
      g.externalFields ∈ T.renormalizationStructures d := by
  rw [h.superficialDegree_eq_of_isStrictlyRenormalizable hG hT ν hν,
    hT.isRenormalizable.mem_renormalizationStructures_iff, Rat.cast_nonneg, sub_nonneg]

end GraphLabeling

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
