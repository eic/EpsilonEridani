/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Norm bounds on powers in a seminormed ring

A bound `‖a‖ ≤ q` on an element of a seminormed ring bounds its positive powers geometrically:
`‖a ^ n‖ ≤ q ^ n` for `0 < n`. This combines Mathlib's submultiplicativity bound `norm_pow_le'`
with monotonicity of `x ↦ x ^ n` on `[0, ∞)`.

## Main statements

* `norm_pow_le_pow_of_norm_le`: if `‖a‖ ≤ q` and `0 < n`, then `‖a ^ n‖ ≤ q ^ n`.
-/

public section

variable {R : Type*} [SeminormedRing R]

/-- If `‖a‖ ≤ q` in a seminormed ring, then `‖a ^ n‖ ≤ q ^ n` for every `n > 0`. The positivity
of `n` is needed because `‖1‖` may exceed `1`; see `norm_pow_le'`. -/
theorem norm_pow_le_pow_of_norm_le {a : R} {q : ℝ} (h : ‖a‖ ≤ q) {n : ℕ} (hn : 0 < n) :
    ‖a ^ n‖ ≤ q ^ n :=
  (norm_pow_le' a hn).trans (pow_le_pow_left₀ (norm_nonneg a) h n)
