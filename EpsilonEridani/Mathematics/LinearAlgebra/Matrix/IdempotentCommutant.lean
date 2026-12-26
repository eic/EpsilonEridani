/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.CharZero.Defs
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.Tactic.NoncommRing

/-!
# Matrices commuting with an anticommuting pair of involutions

Over a field of characteristic zero an idempotent `e` of trace two has a two-dimensional image. Two
anticommuting involutions `a` and `b` that commute with `e` act on that image irreducibly, like two
Pauli matrices, so a matrix that commutes with `e`, `a` and `b` is a multiple of `e` on it
(`Matrix.IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two`). For the projector on the spin states
of a massive spin-half particle, with `a` and `b` the spin matrices of two reflections, this says
that an operator invariant under both reflections does not depend on the spin.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [Field K] {e : Matrix n n K}

/-- **Schur's lemma for an anticommuting pair of involutions on a two-dimensional image.** Let `e`
be an idempotent matrix of trace two commuting with the involutions `a` and `b`, and let `a` and `b`
anticommute. A matrix that commutes with `e`, `a` and `b` is a multiple of `e` on the image
of `e`. -/
theorem IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two [CharZero K] [DecidableEq n]
    (he : IsIdempotentElem e) (ht : e.trace = 2) {a b A : Matrix n n K} (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b = -(b * a)) (hea : Commute e a) (heb : Commute e b)
    (hAe : Commute A e) (hAa : Commute A a) (hAb : Commute A b) : ∃ c : K, A * e = c • e := by
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have htr : (e * a).trace = 0 := by
    refine self_eq_neg.mp ?_
    calc (e * a).trace = (e * a * b * b).trace := by rw [mul_assoc _ b b, hb, mul_one]
      _ = (b * e * a * b).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (e * (b * a) * b).trace := by rw [← heb.eq, mul_assoc e b a]
      _ = (-(e * a * (b * b))).trace := by rw [hba]; noncomm_ring
      _ = -(e * a).trace := by rw [hb, mul_one, trace_neg]
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  -- `f = e (1 + a) / 2` projects on the vectors of the image of `e` with `a = 1`
  have hep : Commute e (TauCeti.halfOneAdd K a) := (TauCeti.commute_halfOneAdd K hea.symm).symm
  have hf : IsIdempotentElem (e * TauCeti.halfOneAdd K a) :=
    he.mul_of_commute hep (TauCeti.isIdempotentElem_halfOneAdd K ha)
  have hft : (e * TauCeti.halfOneAdd K a).trace = 1 := by
    rw [TauCeti.halfOneAdd_def, mul_smul_comm, trace_smul, mul_add, mul_one, trace_add, ht, htr,
      add_zero, smul_eq_mul, invOf_mul_self]
  have hAf : Commute A (e * TauCeti.halfOneAdd K a) :=
    hAe.mul_right (TauCeti.commute_halfOneAdd K hAa.symm).symm
  obtain ⟨c, hc⟩ := exists_mul_mul_eq_smul_of_rank_le_one
    (IsIdempotentElem.rank_eq_of_trace_eq hf (k := 1) (by rw [hft, Nat.cast_one])).le A
  rw [mul_assoc, hAf.eq, ← mul_assoc, hf.eq, ← hAf.eq] at hc
  -- conjugation by `b` carries `f` to the projector on the vectors with `a = -1`
  have hsum : e * TauCeti.halfOneAdd K a + b * (e * TauCeti.halfOneAdd K a) * b = e := by
    rw [← mul_assoc b, ← heb.eq, mul_assoc e b, TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul K hab,
      mul_assoc e, mul_assoc _ b b, hb, mul_one, ← mul_add, TauCeti.halfOneAdd_add_halfOneAdd_neg,
      mul_one]
  refine ⟨c, ?_⟩
  conv_lhs => rw [← hsum]
  conv_rhs => rw [← hsum]
  rw [mul_add, hc, smul_add, ← mul_assoc, ← mul_assoc, hAb.eq, mul_assoc b A, hc, mul_smul_comm,
    smul_mul_assoc]

end Matrix
