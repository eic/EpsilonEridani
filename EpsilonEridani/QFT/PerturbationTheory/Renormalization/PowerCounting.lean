/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.List

/-!
# Power counting from field and vertex labels

For a connected graph the label expression for its superficial degree is the space-time
dimension minus the total dimension of the external legs and of the vertex couplings.
This file studies that expression independently of the incidence data of a graph.

* `TheoryDatum.renormalizability_trichotomy` separates theories with only dimensionless
  couplings, those with a positive-dimensional coupling and none negative, and those with
  a negative-dimensional coupling.
* `TheoryDatum.IsRenormalizable.mem_renormalizationStructures_iff` gives a bound involving
  only the external legs, uniform in the number of vertices and hence in loop order.
* `TheoryDatum.finite_renormalizationStructures_iff` identifies precisely when the set
  allowed by power counting is finite for a nonempty finite field alphabet.

Power counting alone does not impose incidence constraints or symmetries. For example, an
odd number of scalar legs can pass a dimension bound even if all vertices have even valence.

The dimension conventions follow J. C. Collins, *Renormalization*, chapter 5.
-/

public section

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

/-- A vertex type records the incident fields with multiplicity and the total number of
derivatives at the vertex. -/
@[ext]
structure VertexType (F : Type*) where
  /-- Field labels on the half-edges. -/
  fields : Multiset F
  /-- Number of derivatives, each of mass dimension one. -/
  derivatives : ℕ
  deriving DecidableEq

/-- Power-counting data of a theory with field labels in `F`. Only the finiteness results
require `F` to be finite. Rational dimensions allow half-integral fermion dimensions. -/
@[ext]
structure TheoryDatum (F : Type*) where
  /-- Canonical field dimensions as a function of the space-time dimension. -/
  fieldDim : ℕ → F → ℚ
  /-- Allowed interaction vertices. -/
  vertices : Finset (VertexType F)

namespace TheoryDatum

variable {F : Type*} (T : TheoryDatum F) (d : ℕ)

/-- The dimension of a vertex coupling is what remains of the Lagrangian dimension `d`
after accounting for fields and derivatives. -/
def couplingDim (v : VertexType F) : ℚ :=
  d - (v.fields.map (T.fieldDim d)).sum - v.derivatives

theorem couplingDim_def (v : VertexType F) :
    T.couplingDim d v = d - (v.fields.map (T.fieldDim d)).sum - v.derivatives := (rfl)

/-- The coupling dimensions depend on the field dimensions of the theory, not on its set of
allowed vertices. -/
@[simp]
theorem couplingDim_with_vertices (S : Finset (VertexType F)) (v : VertexType F) :
    ({ T with vertices := S } : TheoryDatum F).couplingDim d v = T.couplingDim d v := by
  simp only [couplingDim_def]

/-- A theory is renormalizable by power counting if every coupling dimension is nonnegative. -/
def IsRenormalizable : Prop :=
  ∀ v ∈ T.vertices, 0 ≤ T.couplingDim d v

theorem isRenormalizable_iff :
    T.IsRenormalizable d ↔ ∀ v ∈ T.vertices, 0 ≤ T.couplingDim d v := Iff.rfl

theorem not_isRenormalizable_iff :
    ¬ T.IsRenormalizable d ↔ ∃ v ∈ T.vertices, T.couplingDim d v < 0 := by
  simp [isRenormalizable_iff]

/-- Strict renormalizability means that all couplings are dimensionless. -/
def IsStrictlyRenormalizable : Prop :=
  ∀ v ∈ T.vertices, T.couplingDim d v = 0

theorem isStrictlyRenormalizable_iff :
    T.IsStrictlyRenormalizable d ↔ ∀ v ∈ T.vertices, T.couplingDim d v = 0 := Iff.rfl

/-- Allowing one more vertex keeps a theory renormalizable exactly when the coupling of the new
vertex has nonnegative dimension. -/
theorem isRenormalizable_insert_iff [DecidableEq F] (v : VertexType F) :
    ({ T with vertices := insert v T.vertices } : TheoryDatum F).IsRenormalizable d ↔
      0 ≤ T.couplingDim d v ∧ T.IsRenormalizable d := by
  simp only [isRenormalizable_iff, couplingDim_with_vertices, Finset.forall_mem_insert]

/-- Allowing one more vertex keeps a theory strictly renormalizable exactly when the coupling of
the new vertex is dimensionless. -/
theorem isStrictlyRenormalizable_insert_iff [DecidableEq F] (v : VertexType F) :
    ({ T with vertices := insert v T.vertices } : TheoryDatum F).IsStrictlyRenormalizable d ↔
      T.couplingDim d v = 0 ∧ T.IsStrictlyRenormalizable d := by
  simp only [isStrictlyRenormalizable_iff, couplingDim_with_vertices, Finset.forall_mem_insert]

variable {T d}

theorem IsStrictlyRenormalizable.isRenormalizable (h : T.IsStrictlyRenormalizable d) :
    T.IsRenormalizable d :=
  fun v hv => (h v hv).ge

/-- The mutually exclusive power-counting cases, including the superrenormalizable case
where at least one coupling has positive dimension and none has negative dimension. -/
theorem renormalizability_trichotomy (T : TheoryDatum F) (d : ℕ) :
    T.IsStrictlyRenormalizable d ∨
      (T.IsRenormalizable d ∧ ∃ v ∈ T.vertices, 0 < T.couplingDim d v) ∨
      ∃ v ∈ T.vertices, T.couplingDim d v < 0 := by
  by_cases h : T.IsRenormalizable d
  · by_cases hs : T.IsStrictlyRenormalizable d
    · exact .inl hs
    simp only [isStrictlyRenormalizable_iff, not_forall] at hs
    obtain ⟨v, hv, hne⟩ := hs
    exact .inr (.inl ⟨h, v, hv, lt_of_le_of_ne (h v hv) (Ne.symm hne)⟩)
  · exact .inr (.inr ((T.not_isRenormalizable_iff d).mp h))

variable (T d)

/-- The label expression for the superficial degree, with separate multisets of external
legs and allowed vertices. Repeated occurrences of a vertex type count separately. -/
def labelDegree (legs : Multiset F) (vs : Multiset ↥T.vertices) : ℚ :=
  d - (legs.map (T.fieldDim d)).sum - (vs.map fun v => T.couplingDim d v.val).sum

theorem labelDegree_def (legs : Multiset F) (vs : Multiset ↥T.vertices) :
    T.labelDegree d legs vs =
      d - (legs.map (T.fieldDim d)).sum - (vs.map fun v => T.couplingDim d v.val).sum := (rfl)

@[simp]
theorem labelDegree_zero (legs : Multiset F) :
    T.labelDegree d legs 0 = d - (legs.map (T.fieldDim d)).sum := by
  simp [labelDegree_def]

@[simp]
theorem labelDegree_cons (legs : Multiset F) (v : ↥T.vertices) (vs : Multiset ↥T.vertices) :
    T.labelDegree d legs (v ::ₘ vs) = T.labelDegree d legs vs - T.couplingDim d v := by
  simp only [labelDegree_def, Multiset.map_cons, Multiset.sum_cons, sub_add_eq_sub_sub_swap]

/-- External field multisets allowed by power counting for some multiplicities of the
interaction vertices. This is an upper bound on the structures realized by divergent graphs. -/
def renormalizationStructures : Set (Multiset F) :=
  {legs | ∃ vs, 0 ≤ T.labelDegree d legs vs}

variable {T d} {legs : Multiset F}

theorem mem_renormalizationStructures_iff :
    legs ∈ T.renormalizationStructures d ↔ ∃ vs, 0 ≤ T.labelDegree d legs vs := Iff.rfl

/-- Nonnegative coupling dimensions give a uniform upper bound for any vertex content. -/
theorem IsRenormalizable.labelDegree_le (h : T.IsRenormalizable d)
    (legs : Multiset F) (vs : Multiset ↥T.vertices) :
    T.labelDegree d legs vs ≤ d - (legs.map (T.fieldDim d)).sum := by
  rw [labelDegree_def]
  refine sub_le_self _ (Multiset.sum_nonneg fun x hx => ?_)
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
  exact h v v.property

/-- In a strictly renormalizable theory the external legs alone determine the degree. -/
theorem IsStrictlyRenormalizable.labelDegree_eq (h : T.IsStrictlyRenormalizable d)
    (legs : Multiset F) (vs : Multiset ↥T.vertices) :
    T.labelDegree d legs vs = d - (legs.map (T.fieldDim d)).sum := by
  rw [labelDegree_def, sub_eq_self]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
  exact h v v.property

/-- In a renormalizable theory the power-counting test reduces to a bound on the total
external dimension, with no reference to the vertex multiplicities. -/
@[simp]
theorem IsRenormalizable.mem_renormalizationStructures_iff (h : T.IsRenormalizable d) :
    legs ∈ T.renormalizationStructures d ↔ (legs.map (T.fieldDim d)).sum ≤ d := by
  rw [TheoryDatum.mem_renormalizationStructures_iff]
  exact ⟨fun ⟨vs, hv⟩ => sub_nonneg.mp (hv.trans (h.labelDegree_le legs vs)),
    fun hl => ⟨0, by simpa using sub_nonneg.mpr hl⟩⟩

/-- For four-dimensional theories with fields of dimension one and Dirac fields of dimension
three halves, the number of Dirac legs determines the maximum total number of legs. The
predicate `p` selects the dimension-three-halves fields, including their conjugates. -/
theorem IsRenormalizable.mem_renormalizationStructures_iff_of_fieldDim_eq_ite
    (h : T.IsRenormalizable 4)
    (p : F → Prop) [DecidablePred p]
    (hdim : ∀ f, T.fieldDim 4 f = if p f then 3 / 2 else 1) (legs : Multiset F) :
    legs ∈ T.renormalizationStructures 4 ↔
      (legs.countP p = 0 ∧ legs.card ≤ 4) ∨
      (legs.countP p = 1 ∧ legs.card ≤ 3) ∨
      (legs.countP p = 2 ∧ legs.card ≤ 3) := by
  have hsum : (legs.map (T.fieldDim 4)).sum = (legs.card : ℚ) + (legs.countP p : ℚ) / 2 := by
    induction legs using Multiset.induction_on with
    | empty => simp
    | cons f legs ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.countP_cons, ih, hdim]
      by_cases hf : p f <;> simp [hf] <;> ring
  rw [h.mem_renormalizationStructures_iff, hsum]
  norm_num only [Nat.cast_ofNat]
  have hbound : (legs.card : ℚ) + (legs.countP p : ℚ) / 2 ≤ 4 ↔
      2 * legs.card + legs.countP p ≤ 8 := by
    rw [← Nat.cast_le (α := ℚ), Nat.cast_add, Nat.cast_mul]
    norm_num
    constructor <;> intro hle <;> linarith
  rw [hbound]
  have hcount := Multiset.countP_le_card p legs
  omega

/-- With a negative-dimensional coupling, arbitrarily many copies of its vertex can
compensate any external dimension in the label expression. -/
theorem renormalizationStructures_eq_univ (h : ¬ T.IsRenormalizable d) :
    T.renormalizationStructures d = Set.univ := by
  obtain ⟨v, hv, hneg⟩ := (T.not_isRenormalizable_iff d).mp h
  refine Set.eq_univ_of_forall fun legs => ?_
  obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr hneg) ((legs.map (T.fieldDim d)).sum - d)
  rw [mem_renormalizationStructures_iff]
  refine ⟨Multiset.replicate n ⟨v, hv⟩, ?_⟩
  rw [labelDegree_def, Multiset.map_replicate, Multiset.sum_replicate, sub_nonneg]
  simpa [neg_sub] using (neg_lt_neg hn).le

/-- Any lower bound `m` on the dimensions of the external fields gives `#legs • m ≤ d`.
For positive `m` this bounds the number of legs by `d / m`. -/
theorem IsRenormalizable.card_nsmul_le (h : T.IsRenormalizable d)
    {m : ℚ} (hm : ∀ f ∈ legs, m ≤ T.fieldDim d f)
    (hl : legs ∈ T.renormalizationStructures d) :
    legs.card • m ≤ (d : ℚ) := by
  refine le_trans ?_ (h.mem_renormalizationStructures_iff.mp hl)
  rw [← Multiset.card_map (T.fieldDim d) legs]
  apply Multiset.card_nsmul_le_sum
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hx
  exact hm f hf

/-- Positive field dimensions make the uniform bound on the external legs finite. -/
theorem IsRenormalizable.finite_renormalizationStructures [Finite F]
    (h : T.IsRenormalizable d) (hpos : ∀ f, 0 < T.fieldDim d f) :
    (T.renormalizationStructures d).Finite := by
  cases isEmpty_or_nonempty F with
  | inl _ => exact Set.toFinite _
  | inr _ =>
    obtain ⟨f, -, hf⟩ := Set.exists_min_image Set.univ (T.fieldDim d)
      Set.finite_univ Set.univ_nonempty
    obtain ⟨n, hn⟩ := exists_lt_nsmul (hpos f) (d : ℚ)
    refine ((List.finite_length_le F n).image (fun l : List F => (l : Multiset F))).subset
      fun legs hl => ⟨legs.toList, ?_, legs.coe_toList⟩
    rw [Set.mem_ofPred, Multiset.length_toList, ← nsmul_le_nsmul_iff_left (hpos f)]
    exact (h.card_nsmul_le (fun g _ => hf g (Set.mem_univ _)) hl).trans hn.le

/-- A field of nonpositive dimension would permit arbitrarily many identical external legs
even with no vertices. -/
theorem fieldDim_pos_of_finite_renormalizationStructures
    (h : (T.renormalizationStructures d).Finite) (f : F) : 0 < T.fieldDim d f := by
  by_contra! hf
  refine h.not_infinite (Set.infinite_of_injective_forall_mem
    (Multiset.replicate_left_injective f) fun n => ?_)
  rw [mem_renormalizationStructures_iff]
  refine ⟨0, ?_⟩
  rw [labelDegree_zero, Multiset.map_replicate, Multiset.sum_replicate, sub_nonneg]
  exact (nsmul_nonpos hf n).trans (Nat.cast_nonneg _)

/-- For a nonempty finite set of fields the structures allowed by power counting are finite
exactly for renormalizable theories with strictly positive field dimensions. -/
theorem finite_renormalizationStructures_iff [Finite F] [Nonempty F] :
    (T.renormalizationStructures d).Finite ↔
      T.IsRenormalizable d ∧ ∀ f, 0 < T.fieldDim d f := by
  refine ⟨fun h => ⟨?_, fieldDim_pos_of_finite_renormalizationStructures h⟩,
    fun ⟨hr, hp⟩ => hr.finite_renormalizationStructures hp⟩
  by_contra hn
  rw [renormalizationStructures_eq_univ hn] at h
  exact Set.infinite_univ h

end TheoryDatum

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
