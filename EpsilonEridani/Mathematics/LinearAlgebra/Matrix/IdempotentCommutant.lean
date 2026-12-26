/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.CharZero.Defs
import TauCeti.LinearAlgebra.Trace.Idempotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Matrices commuting with an anticommuting pair of involutions

Over a field of characteristic zero an idempotent matrix `e` of trace one has a one-dimensional
image, so `e A e` is a multiple of `e` for every matrix `A`
(`Matrix.IsIdempotentElem.exists_mul_mul_eq_smul_of_trace_eq_one`).

An idempotent `e` of trace two has a two-dimensional image. Two anticommuting involutions `a` and
`b` that commute with `e` act on that image irreducibly, like two Pauli matrices, so a matrix that
commutes with `e`, `a` and `b` is a multiple of `e` on it
(`Matrix.IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two`). For the projector on the spin states
of a massive spin-half particle, with `a` and `b` the spin matrices of two reflections, this says
that an operator invariant under both reflections does not depend on the spin.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [Field K] [CharZero K] {e : Matrix n n K}

/-- An idempotent matrix `e` of trace one compresses every matrix to a multiple of itself. -/
theorem IsIdempotentElem.exists_mul_mul_eq_smul_of_trace_eq_one (he : IsIdempotentElem e)
    (ht : e.trace = 1) (A : Matrix n n K) : ∃ c : K, e * A * e = c • e := by
  have hrank : Module.finrank K (LinearMap.range e.mulVecLin) = 1 := by
    rw [finrank_range_mulVecLin]
    exact IsIdempotentElem.rank_eq_of_trace_eq he (by simpa using ht)
  obtain ⟨⟨v, hv⟩, -, hspan⟩ := finrank_eq_one_iff'.mp hrank
  -- `v` spans the image of `e`, and `e A v = c v`
  have hmem (x : n → K) : ∃ l : K, l • v = e *ᵥ x := by
    obtain ⟨l, hl⟩ := hspan ⟨e *ᵥ x, x, by simp⟩
    exact ⟨l, congrArg Subtype.val hl⟩
  obtain ⟨c, hc⟩ := hmem (A *ᵥ v)
  refine ⟨c, ext_iff_mulVec.mpr fun x => ?_⟩
  obtain ⟨l, hl⟩ := hmem x
  rw [← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, ← hl, mulVec_smul, mulVec_smul, ← hc,
    smul_comm]

/-- **Schur's lemma for an anticommuting pair of involutions on a two-dimensional image.** Let `e`
be an idempotent matrix of trace two commuting with the involutions `a` and `b`, and let `a` and `b`
anticommute. A matrix that commutes with `e`, `a` and `b` is a multiple of `e` on the image
of `e`. -/
theorem IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two [DecidableEq n]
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
  -- `f = e (1 + a) / 2` projects on the vectors of the image of `e` with `a = 1`
  have hf : IsIdempotentElem ((2⁻¹ : K) • (e * (1 + a))) := by
    have h : e * (1 + a) * (e * (1 + a)) = (2 : K) • (e * (1 + a)) := by
      calc e * (1 + a) * (e * (1 + a))
          = e * e * (1 + a + a + a * a) - e * (e * a - a * e) * (1 + a) := by noncomm_ring
        _ = _ := by rw [he.eq, ha, hea.eq, sub_self, two_smul]; noncomm_ring
    rw [IsIdempotentElem, smul_mul_smul_comm, h, smul_smul]
    norm_num
  have hft : ((2⁻¹ : K) • (e * (1 + a))).trace = 1 := by
    rw [trace_smul, mul_add, mul_one, trace_add, ht, htr, add_zero, smul_eq_mul,
      inv_mul_cancel₀ two_ne_zero]
  have hAf : Commute A ((2⁻¹ : K) • (e * (1 + a))) :=
    (hAe.mul_right ((Commute.one_right A).add_right hAa)).smul_right _
  obtain ⟨c, hc⟩ := IsIdempotentElem.exists_mul_mul_eq_smul_of_trace_eq_one hf hft A
  rw [mul_assoc, hAf.eq, ← mul_assoc, hf.eq, ← hAf.eq] at hc
  -- conjugation by `b` carries `f` to the projector on the vectors with `a = -1`
  have hsum : (2⁻¹ : K) • (e * (1 + a)) + b * ((2⁻¹ : K) • (e * (1 + a))) * b = e := by
    have h : b * (e * (1 + a)) * b = e * (1 - a) := by
      calc b * (e * (1 + a)) * b = b * e * b + b * e * a * b := by noncomm_ring
        _ = e * (b * b) + e * (b * a) * b := by rw [← heb.eq]; noncomm_ring
        _ = e * (b * b) - e * a * (b * b) := by rw [hba]; noncomm_ring
        _ = _ := by rw [hb]; noncomm_ring
    rw [mul_smul_comm, smul_mul_assoc, h, ← smul_add, ← mul_add,
      show (1 + a + (1 - a) : Matrix n n K) = (2 : K) • 1 by rw [two_smul]; abel, mul_smul_comm,
      mul_one, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨c, ?_⟩
  conv_lhs => rw [← hsum]
  conv_rhs => rw [← hsum]
  rw [mul_add, hc, smul_add, ← mul_assoc, ← mul_assoc, hAb.eq, mul_assoc b A, hc, mul_smul_comm,
    smul_mul_assoc]

end Matrix
