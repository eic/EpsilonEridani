/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The determinant of `1 - i D K` for complex matrices

Two facts about the determinant of `1 - i D K` for complex square matrices `D` and `K`: its complex
conjugate, and a condition on the imaginary part of `K` under which it is non-zero.

## Main results

* `Matrix.det_one_sub_I_smul_neg_conjTranspose_mul`: the matrices `-Dᴴ` and `Kᴴ` give the complex
  conjugate determinant.
* `Matrix.isUnit_det_one_sub_I_smul_diagonal_mul`: `1 - i d K` is invertible for a diagonal matrix
  `d` whose entries are zero or of positive real part and a matrix `K` whose imaginary part is
  non-negative as a quadratic form.
-/

public section

namespace Matrix

open Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of `1 - i (-Dᴴ) Kᴴ` is the complex conjugate of the determinant of
`1 - i D K`. -/
theorem det_one_sub_I_smul_neg_conjTranspose_mul (D K : Matrix n n ℂ) :
    (1 - I • (-Dᴴ * Kᴴ)).det = star (1 - I • (D * K)).det := by
  rw [← det_conjTranspose, ← Matrix.smul_mul, det_one_sub_mul_comm]
  congr 1
  simp [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]

/-- Let the entries of a diagonal matrix `d` be zero or of positive real part, and let `K` have
non-negative imaginary part as a quadratic form, `0 ≤ Im (v* K v)` for all `v`. Then `1 - i d K` is
invertible. -/
theorem isUnit_det_one_sub_I_smul_diagonal_mul {d : n → ℂ} (hd : ∀ i, d i ≠ 0 → 0 < (d i).re)
    {K : Matrix n n ℂ} (hK : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ K *ᵥ v).im) :
    IsUnit (1 - I • (diagonal d * K)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  -- A null vector satisfies `v = i d w` with `w = K v`, so `Im (v* K v) = -∑ Re dᵢ |wᵢ|²`.
  set w := K *ᵥ v with hw
  have hvw (i : n) : v i = I * (d i * w i) := by
    have := congrFun hv i
    rwa [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, ← hw, Pi.sub_apply, Pi.smul_apply,
      mulVec_diagonal, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
  have him : (star v ⬝ᵥ w).im = -∑ i, (d i).re * normSq (w i) := by
    rw [dotProduct, im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, hvw i, normSq_apply]
    simp only [star_def, map_mul, conj_I, mul_im, mul_re, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im]
    ring
  have hnonneg (i : n) : 0 ≤ (d i).re * normSq (w i) := by
    rcases eq_or_ne (d i) 0 with h | h
    · simp [h]
    · exact mul_nonneg (hd i h).le (normSq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).1
    (le_antisymm (by linarith [hK v]) (Finset.sum_nonneg fun i _ ↦ hnonneg i))
  refine hv0 (funext fun i ↦ ?_)
  rw [hvw i, Pi.zero_apply]
  rcases eq_or_ne (d i) 0 with h | h
  · simp [h]
  · have := (mul_eq_zero.1 (hzero i (Finset.mem_univ i))).resolve_left (hd i h).ne'
    simp [normSq_eq_zero.1 this]

end Matrix
