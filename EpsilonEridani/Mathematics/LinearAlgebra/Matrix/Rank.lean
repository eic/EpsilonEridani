/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Matrix rank and trace

Over a nontrivial commutative ring, a square matrix has full rank exactly when its determinant
is a non-zero-divisor (`Matrix.rank_eq_card_iff_det_mem_nonZeroDivisors`); over an integral
domain, exactly when its determinant is nonzero (`Matrix.rank_eq_card_iff_det_ne_zero`). Mathlib
has the forward directions as `Matrix.rank_of_det_mem_nonZeroDivisors` and
`Matrix.rank_of_det_ne_zero`; the converse goes through TauCeti's
`Matrix.rank_eq_card_iff_mulVec_injective` and Mathlib's
`Matrix.nonsingular_iff_det_mem_nonZeroDivisors`.

At the other end, a matrix `e` of rank at most one over a field compresses every matrix `A` to a
multiple of itself, `e A e = c e` (`Matrix.exists_mul_mul_eq_smul_of_rank_le_one`).

Over an integral domain, if a matrix squares to a scalar multiple of itself, its trace
is that scalar times its rank (`EpsilonEridani.trace_eq_mul_rank_of_mul_self_eq_smul`).
-/

public section

namespace Matrix

/-- Over a nontrivial commutative ring, a square matrix has rank equal to its size exactly when
its determinant is a non-zero-divisor. -/
theorem rank_eq_card_iff_det_mem_nonZeroDivisors {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Nontrivial R] {A : Matrix n n R} :
    A.rank = Fintype.card n ↔ A.det ∈ nonZeroDivisors R := by
  rw [rank_eq_card_iff_mulVec_injective, mulVec_injective_iff, linearIndependent_col_iff,
    nonsingular_iff_det_mem_nonZeroDivisors]

/-- Over an integral domain, a square matrix has rank equal to its size exactly when its
determinant is nonzero. -/
theorem rank_eq_card_iff_det_ne_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [IsDomain R] {A : Matrix n n R} : A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  rw [rank_eq_card_iff_det_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

/-- A matrix `e` of rank at most one compresses every matrix to a multiple of itself. -/
theorem exists_mul_mul_eq_smul_of_rank_le_one {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    {e : Matrix m n K} (h : e.rank ≤ 1) (A : Matrix n m K) : ∃ c : K, e * A * e = c • e := by
  rw [← finrank_range_mulVecLin] at h
  obtain ⟨⟨v, hv⟩, hspan⟩ := finrank_le_one_iff.mp h
  -- `v` spans the image of `e`, and `e A v = c v`
  have hmem (x : n → K) : ∃ l : K, l • v = e *ᵥ x := by
    obtain ⟨l, hl⟩ := hspan ⟨e *ᵥ x, x, by simp⟩
    exact ⟨l, congrArg Subtype.val hl⟩
  obtain ⟨c, hc⟩ := hmem (A *ᵥ v)
  refine ⟨c, ext_iff_mulVec.mpr fun x => ?_⟩
  obtain ⟨l, hl⟩ := hmem x
  rw [← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, ← hl, mulVec_smul, mulVec_smul, ← hc,
    smul_comm]

end Matrix

namespace EpsilonEridani

open Matrix

/-- If a square matrix over a domain squares to a scalar multiple of itself, its trace is
that scalar times its rank. -/
theorem trace_eq_mul_rank_of_mul_self_eq_smul {R n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] {S : Matrix n n R} {a : R} (h : S * S = a • S) :
    S.trace = a * (S.rank : R) := by
  classical
  have ht := TauCeti.LinearMap.trace_eq_mul_finrank_range
    (f := S.mulVecLin) (by
      calc
        S.mulVecLin * S.mulVecLin = (S * S).mulVecLin := by
          rw [mulVecLin_mul, Module.End.mul_eq_comp]
        _ = a • S.mulVecLin := by
          rw [h]
          apply LinearMap.ext
          intro v
          simp only [Matrix.mulVecLin_apply, LinearMap.smul_apply, Matrix.smul_mulVec])
  rwa [trace_mulVecLin_eq, finrank_range_mulVecLin] at ht

end EpsilonEridani
