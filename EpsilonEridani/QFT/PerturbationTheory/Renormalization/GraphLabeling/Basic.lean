/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.PowerCounting
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SuperficialDegree
public import TauCeti.Combinatorics.Graph.EdgeEnds
import TauCeti.Data.Multiset.Filter
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Labelled power counting

An unordered pair of vertex-field labels records the two half-edges of every internal line
of a multigraph, including both ends of a self-loop. External legs have their own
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

/-- Labels for an internal multigraph and a separate type of external legs.
The vertex types belong to the theory. The two end labels of an edge are independent,
allowing, for example, a quark and antiquark to be the ends of a Dirac propagator. -/
@[ext]
structure GraphLabeling {F α β : Type*} (T : TheoryDatum F) (G : Graph α β) (L : Type*) where
  /-- Interaction type at each actual vertex. -/
  vertexType : V(G) → ↥T.vertices
  /-- The unordered pair of labelled endpoints of each internal line. -/
  endFields : E(G) → Sym2 (V(G) × F)
  /-- The vertices of the labelled endpoints are the endpoints of the underlying edge. -/
  endFields_map_fst : ∀ e, (endFields e).map Prod.fst = G.edgeEnds e
  /-- Field at each external leg. -/
  legField : L → F

namespace GraphLabeling

attribute [simp] endFields_map_fst

variable {F α β L : Type*} {T : TheoryDatum F} {G : Graph α β}
variable (g : GraphLabeling T G L)

/-- The vertex of a labelled end is incident to its line. -/
theorem inc_of_mem_endFields {e : E(G)} {p : V(G) × F} (hp : p ∈ g.endFields e) :
    G.Inc e p.1 := by
  apply (G.mem_edgeEnds_iff e p.1).mp
  rw [← g.endFields_map_fst]
  exact Sym2.mem_map.mpr ⟨p, hp, rfl⟩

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
  ∀ e : E(G), 2 * ν e = d -
    ((g.endFields e).toMultiset.map fun p => (T.fieldDim d p.2 : ℝ)).sum

theorem hasPropagatorPowers_iff (d : ℕ) (ν : β → ℝ) :
    g.HasPropagatorPowers d ν ↔ ∀ e : E(G),
      2 * ν e = d -
        ((g.endFields e).toMultiset.map fun p => (T.fieldDim d p.2 : ℝ)).sum := Iff.rfl

open Classical in
/-- The line ends and external legs at vertices in `W`, tagged by their ambient source.
Lines in `I` are excluded. Both ends of a loop at a vertex in `W` contribute. -/
noncomputable def taggedLegLabelsOn [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) :
    Multiset ((L ⊕ E(G)) × (V(G) × F)) :=
  (((univ.filter fun e : E(G) => (e : β) ∉ I).val.bind
    fun e => (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)) +
    univ.val.map fun l => (Sum.inl l, (attach l, g.legField l))).filter fun p => p.2.1 ∈ W

open Classical in
/-- The tagged enumeration selects ends of lines outside `I` and ambient legs attached in `W`. -/
theorem taggedLegLabelsOn_def [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) :
    g.taggedLegLabelsOn attach I W =
      (((univ.filter fun e : E(G) => (e : β) ∉ I).val.bind
        fun e => (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)) +
        univ.val.map fun l => (Sum.inl l, (attach l, g.legField l))).filter
          fun p => p.2.1 ∈ W := (rfl)

/-- Filtering tagged legs to a smaller vertex set gives the tagged legs on that set. -/
@[simp]
theorem filter_taggedLegLabelsOn_of_subset [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) {W W' : Set V(G)} [DecidablePred (· ∈ W')]
    (h : W' ⊆ W) :
    (g.taggedLegLabelsOn attach I W).filter (fun p => p.2.1 ∈ W') =
      g.taggedLegLabelsOn attach I W' := by
  classical
  rw [taggedLegLabelsOn_def, taggedLegLabelsOn_def, Multiset.filter_filter]
  -- The filter in `taggedLegLabelsOn` uses classical decidability.
  exact @Multiset.filter_congr _ _ _ _ (fun _ => Classical.propDecidable _) _
    fun p _ => and_iff_left_of_imp (fun hp => h hp)

/-- Excluding fewer lines adds tagged ends while keeping the vertex selection fixed. -/
theorem taggedLegLabelsOn_le_of_subset [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) {I J : Set β} (W : Set V(G)) (h : I ⊆ J) :
    g.taggedLegLabelsOn attach J W ≤ g.taggedLegLabelsOn attach I W := by
  classical
  have hEdges : (univ.filter fun e : E(G) => (e : β) ∉ J) ⊆
      (univ.filter fun e : E(G) => (e : β) ∉ I) :=
    fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, fun hi => (Finset.mem_filter.mp he).2 (h hi)⟩
  obtain ⟨rest, hRest⟩ := Multiset.le_iff_exists_add.mp (Finset.val_le_iff.mpr hEdges)
  rw [taggedLegLabelsOn_def, taggedLegLabelsOn_def, hRest, Multiset.add_bind]
  exact Multiset.filter_le_filter _ (add_le_add_left (Multiset.le_add_right _ _) _)

/-- A tagged ambient leg occurs at exactly its retained attachment and field. -/
@[simp]
theorem inl_mem_taggedLegLabelsOn [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) {a : L} {p : V(G) × F} :
    (Sum.inl a, p) ∈ g.taggedLegLabelsOn attach I W ↔
      p = (attach a, g.legField a) ∧ p.1 ∈ W := by
  classical
  simp [taggedLegLabelsOn_def, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map,
    eq_comm (a := p)]

/-- A tagged internal end occurs exactly when its line lies outside `I` and its vertex lies
in `W`. -/
@[simp]
theorem inr_mem_taggedLegLabelsOn [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) {e : E(G)} {p : V(G) × F} :
    (Sum.inr e, p) ∈ g.taggedLegLabelsOn attach I W ↔
      ((e : β) ∉ I ∧ p ∈ g.endFields e) ∧ p.1 ∈ W := by
  classical
  simp [taggedLegLabelsOn_def, Multiset.mem_add, Multiset.mem_bind,
    Multiset.mem_map]

private theorem map_swap_taggedEnds (s : Finset E(G)) :
    (s.val.bind fun e => (g.endFields e).toMultiset.map
        fun p => ((Sum.inr e : L ⊕ E(G)), p)).map Prod.swap =
      ∑ e : s, (g.endFields e).toMultiset.map fun p => (p, Sum.inr (e : E(G))) := by
  rw [Multiset.map_bind, Finset.sum_coe_sort s (fun e : E(G) =>
    (g.endFields e).toMultiset.map fun p => (p, (Sum.inr e : L ⊕ E(G)))),
    Finset.sum_eq_multiset_sum]
  simp only [Multiset.bind, Multiset.join, Multiset.map_map, Function.comp_def, Prod.swap]

/-- Each retained ambient leg contributes one occurrence of its tagged label. -/
@[simp]
theorem count_inl_taggedLegLabelsOn [Fintype E(G)] [Fintype L]
    [DecidableEq ((L ⊕ E(G)) × (V(G) × F))]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) (a : L)
    (ha : attach a ∈ W) :
    (g.taggedLegLabelsOn attach I W).count (Sum.inl a, (attach a, g.legField a)) = 1 := by
  classical
  rw [taggedLegLabelsOn_def, Multiset.count_filter_of_pos (a := (Sum.inl a, _)) ha,
    Multiset.count_add]
  have hEnds : ((univ.filter fun e : E(G) => (e : β) ∉ I).val.bind
      fun e => (g.endFields e).toMultiset.map fun p => (Sum.inr e, p)).count
        (Sum.inl a, (attach a, g.legField a)) = 0 := by
    rw [← Multiset.count_map_eq_count' Prod.swap _ Prod.swap_injective,
      g.map_swap_taggedEnds]
    exact Multiset.count_sum_map_prodMk_of_notMem_range _
      (attach a, g.legField a) (by simp)
  have hInjective : Function.Injective
      (fun l : L => ((Sum.inl l : L ⊕ E(G)), (attach l, g.legField l))) :=
    fun _ _ h => Sum.inl_injective (congrArg Prod.fst h)
  rw [hEnds, zero_add, Multiset.count_map_eq_count' _ _ hInjective a]
  simp

/-- For a line outside `I`, each end label at a vertex in `W` occurs with its original
endpoint multiplicity. -/
@[simp]
theorem count_inr_taggedLegLabelsOn [Fintype E(G)] [Fintype L]
    [DecidableEq ((L ⊕ E(G)) × (V(G) × F))] [DecidableEq (V(G) × F)]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) (e : E(G)) (p : V(G) × F)
    (he : (e : β) ∉ I) (hp : p.1 ∈ W) :
    (g.taggedLegLabelsOn attach I W).count (Sum.inr e, p) =
      (g.endFields e).toMultiset.count p := by
  classical
  rw [taggedLegLabelsOn_def, Multiset.count_filter_of_pos (a := (Sum.inr e, p)) hp,
    Multiset.count_add]
  have hLegs : (univ.val.map fun l : L => (Sum.inl l, (attach l, g.legField l))).count
      (Sum.inr e, p) = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    simp
  rw [hLegs, add_zero, ← Multiset.count_map_eq_count' Prod.swap _ Prod.swap_injective,
    g.map_swap_taggedEnds]
  let i : (univ.filter fun j : E(G) => (j : β) ∉ I) := ⟨e, by simp [he]⟩
  exact Multiset.count_sum_map_prodMk_of_injective _
    (Sum.inr_injective.comp Subtype.val_injective) p i

/-- The fields on line ends and external legs at vertices in `W`, excluding the lines in `I`.
Each end contributes separately, including both ends of a loop at a vertex in `W`. -/
noncomputable def fieldsOn [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) : Multiset F :=
  (g.taggedLegLabelsOn attach I W).map (Prod.snd ∘ Prod.snd)

/-- Dropping the source and attachment from each occurrence gives its field. -/
theorem fieldsOn_def [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) :
    g.fieldsOn attach I W = (g.taggedLegLabelsOn attach I W).map (Prod.snd ∘ Prod.snd) := (rfl)

open scoped Classical in
/-- The multiset on `W` counts the surviving internal-line ends and external legs separately. -/
theorem fieldsOn_eq_bind_add_map [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) :
    g.fieldsOn attach I W =
      ((univ.filter fun e : E(G) => (e : β) ∉ I).val.bind fun e =>
        ((g.endFields e).toMultiset.filter fun p => p.1 ∈ W).map Prod.snd) +
      ((univ.filter fun l => attach l ∈ W).val.map g.legField) := by
  classical
  simp only [fieldsOn_def, taggedLegLabelsOn_def, Multiset.filter_add, Multiset.map_add,
    Multiset.filter_bind, Multiset.map_bind, Multiset.filter_map, Multiset.map_map,
    Function.comp_def, Finset.filter_val]

/-- A field on `W` labels a retained line end or an external leg at a vertex in `W`. -/
@[simp]
theorem mem_fieldsOn [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (I : Set β) (W : Set V(G)) {f : F} :
    f ∈ g.fieldsOn attach I W ↔
      (∃ e : E(G), (e : β) ∉ I ∧ ∃ v : V(G), v ∈ W ∧ (v, f) ∈ g.endFields e) ∨
      (∃ l, attach l ∈ W ∧ g.legField l = f) := by
  classical
  simp [fieldsOn_eq_bind_add_map, Multiset.mem_bind, Multiset.mem_map, Prod.exists, and_comm]

section BoundaryFields

variable (attach : L → V(G))

/-- The fields of `G` at vertices in `V(K)`, counted with their multiplicities.
Each external leg attached there contributes its field, and each internal line outside `E(K)`
contributes the field at each of its ends there. -/
noncomputable def boundaryFields [Fintype E(G)] [Fintype L] (K : Graph α β) : Multiset F :=
  g.fieldsOn attach E(K) {v | (v : α) ∈ V(K)}

/-- The boundary fields select vertices in `V(K)` and exclude internal lines in `E(K)`. -/
theorem boundaryFields_def [Fintype E(G)] [Fintype L] (K : Graph α β) :
    g.boundaryFields attach K = g.fieldsOn attach E(K) {v | (v : α) ∈ V(K)} := (rfl)

/-- A boundary field labels an end of an internal line outside `E(K)` at a vertex in `V(K)`,
or an external leg attached to a vertex in `V(K)`. -/
@[simp]
theorem mem_boundaryFields [Fintype E(G)] [Fintype L] (K : Graph α β) {f : F} :
    f ∈ g.boundaryFields attach K ↔
      (∃ e : E(G), (e : β) ∉ E(K) ∧ ∃ v : V(G), (v : α) ∈ V(K) ∧ (v, f) ∈ g.endFields e) ∨
      (∃ l, (attach l : α) ∈ V(K) ∧ g.legField l = f) := by
  simp only [boundaryFields_def, mem_fieldsOn, Set.mem_ofPred_eq]

/-- The boundary fields of the whole graph are its external fields. -/
@[simp]
theorem boundaryFields_self [Fintype E(G)] [Fintype L] :
    g.boundaryFields attach G = g.externalFields := by
  classical
  simp [boundaryFields_def, fieldsOn_eq_bind_add_map, externalFields_def, Subtype.coe_prop]

end BoundaryFields

variable [DecidableEq V(G)]

/-- The incident field multiset at a vertex. The two ends of a self-loop contribute two
occurrences, and an external leg contributes once at its attachment vertex. -/
def incidentFields [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) : Multiset F :=
  (univ.val.bind fun e => ((g.endFields e).toMultiset.filter fun p => p.1 = v).map Prod.snd) +
    ((univ.filter fun l => attach l = v).val.map g.legField)

theorem incidentFields_def [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) :
    g.incidentFields attach v =
      (univ.val.bind fun e => ((g.endFields e).toMultiset.filter fun p => p.1 = v).map Prod.snd) +
      ((univ.filter fun l => attach l = v).val.map g.legField) := (rfl)

/-- Counting all line ends and leg attachments on one vertex gives its incident fields. -/
@[simp]
theorem fieldsOn_empty_singleton [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) :
    g.fieldsOn attach ∅ {v} = g.incidentFields attach v := by
  classical
  simp [fieldsOn_eq_bind_add_map, incidentFields_def]

@[simp]
theorem mem_incidentFields [Fintype E(G)] [Fintype L]
    (attach : L → V(G)) (v : V(G)) {f : F} :
    f ∈ g.incidentFields attach v ↔
      (∃ e, (v, f) ∈ g.endFields e) ∨
      (∃ l, attach l = v ∧ g.legField l = f) := by
  rw [← fieldsOn_empty_singleton, mem_fieldsOn]
  simp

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
      (∑ e, ((g.endFields e).toMultiset.map fun p => w p.2).sum) + ∑ l, w (g.legField l) := by
  simp only [isVertexCompatible_iff] at h
  simp only [h, incidentFields_def, Multiset.map_add, Multiset.sum_add, Multiset.map_bind,
    Multiset.sum_bind, Multiset.map_map, Function.comp_def, Finset.sum_map_val,
    Finset.sum_add_distrib]
  rw [Finset.sum_fiberwise, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [Multiset.sum_map_filter]
  rw [← Multiset.sum_map_sum]
  simp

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
  have hFields := h.sum_map_fields (fun f => (T.fieldDim d f : ℝ))
  have hPowers := Finset.sum_congr (s₁ := (univ : Finset E(G))) rfl
    (fun e _ => (g.hasPropagatorPowers_iff d ν).mp hν e)
  simp only [superficialDegree_eq_sum, TheoryDatum.labelDegree_def, sum_map_externalFields,
    sum_map_vertexTypes, TheoryDatum.couplingDim_def]
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Set.fintypeCard_eq_ncard, ← Finset.mul_sum, Multiset.map_map, Function.comp_def] at hPowers ⊢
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
