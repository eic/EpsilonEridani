/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Norm bounds on powers in a seminormed ring

A bound `‖a‖ ≤ q` on an element of a seminormed ring bounds its positive powers geometrically:
`‖a ^ n‖ ≤ q ^ n` for `0 < n`. This combines Mathlib's submultiplicativity bound `norm_pow_le'`
with monotonicity of `x ↦ x ^ n` on `[0, ∞)`.

If `‖1 - x‖ ≤ 1`, the binomial expansion of `(1 - x) ^ n`, truncated at any order, has an error of
at most the bound `(n choose m) ‖x‖ ^ m` on the first omitted term, whatever the size of `x`.

## Main statements

* `norm_pow_le_pow_of_norm_le`: if `‖a‖ ≤ q` and `0 < n`, then `‖a ^ n‖ ≤ q ^ n`.
* `norm_one_sub_pow_sub_sum_le`: if `‖1 - x‖ ≤ 1`, the terms of degree less than `m` of the binomial
  expansion of `(1 - x) ^ n` approximate it up to `(n choose m) ‖x‖ ^ m`.
-/

public section

variable {R : Type*} [SeminormedRing R]

/-- If `‖a‖ ≤ q` in a seminormed ring, then `‖a ^ n‖ ≤ q ^ n` for every `n > 0`. The positivity
of `n` is needed because `‖1‖` may exceed `1`; see `norm_pow_le'`. -/
theorem norm_pow_le_pow_of_norm_le {a : R} {q : ℝ} (h : ‖a‖ ≤ q) {n : ℕ} (hn : 0 < n) :
    ‖a ^ n‖ ≤ q ^ n :=
  (norm_pow_le' a hn).trans (pow_le_pow_left₀ (norm_nonneg a) h n)

open Finset in
/-- **The binomial expansion of `(1 - x) ^ n`, truncated at order `m`.** If `‖1 - x‖ ≤ 1`, the sum
of the terms of degree less than `m` differs from `(1 - x) ^ n` by at most
`(n choose m) ‖x‖ ^ m`. This is an upper bound for the norm of the first omitted term, and is equal
to it for example in `ℝ` and `ℂ`. -/
theorem norm_one_sub_pow_sub_sum_le {R : Type*} [SeminormedRing R] [NormOneClass R] {x : R}
    (hx : ‖1 - x‖ ≤ 1) (n m : ℕ) :
    ‖(1 - x) ^ n - ∑ k ∈ range m, (-1) ^ k * (n.choose k : R) * x ^ k‖ ≤
      n.choose m * ‖x‖ ^ m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp [sum_range_succ']
  | succ n ih =>
    cases m with
    | zero => simpa using (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx)
    | succ m =>
      have key : ∀ m, ∑ k ∈ range (m + 1), (-1) ^ k * ((n + 1).choose k : R) * x ^ k =
          ∑ k ∈ range (m + 1), (-1) ^ k * (n.choose k : R) * x ^ k -
            x * ∑ k ∈ range m, (-1) ^ k * (n.choose k : R) * x ^ k := by
        intro m
        rw [sum_range_succ', sum_range_succ' (fun k ↦ (-1) ^ k * (n.choose k : R) * x ^ k),
          mul_sum, add_sub_right_comm, ← sum_sub_distrib]
        congr 1
        · refine sum_congr rfl fun k _ ↦ ?_
          have h₁ : Commute x ((-1) ^ k * (n.choose k : R)) :=
            ((Commute.neg_one_right x).pow_right k).mul_right (Nat.cast_commute _ x).symm
          rw [Nat.choose_succ_succ, ← mul_assoc x, h₁.eq, pow_succ' (-1 : R), pow_succ' x]
          push_cast
          noncomm_ring
        · simp
      calc ‖(1 - x) ^ (n + 1) - ∑ k ∈ range (m + 1), (-1) ^ k * ((n + 1).choose k : R) * x ^ k‖
          = ‖((1 - x) ^ n - ∑ k ∈ range (m + 1), (-1) ^ k * (n.choose k : R) * x ^ k) -
              x * ((1 - x) ^ n - ∑ k ∈ range m, (-1) ^ k * (n.choose k : R) * x ^ k)‖ := by
            rw [key, pow_succ']
            congr 1
            noncomm_ring
        _ ≤ n.choose (m + 1) * ‖x‖ ^ (m + 1) + ‖x‖ * (n.choose m * ‖x‖ ^ m) :=
            (norm_sub_le _ _).trans (add_le_add (ih _)
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))))
        _ = (n + 1).choose (m + 1) * ‖x‖ ^ (m + 1) := by
            rw [Nat.choose_succ_succ]
            push_cast
            ring
