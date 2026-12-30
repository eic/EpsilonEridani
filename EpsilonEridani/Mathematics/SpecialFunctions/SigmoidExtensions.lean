/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Sigmoid extensions

Extensions to `Mathlib.Analysis.SpecialFunctions.Sigmoid`: the bound `Real.sigmoid_le_exp`,
`sigmoid x ≤ exp x`. It dominates the logistic function by its exponential tail, which is what
makes the logistic (Woods–Saxon) nuclear density profile integrable over `ℝ³`
(`EpsilonEridani.Particles.Nuclei.integrable_woodsSaxonDensity_norm`). The bound
`EpsilonEridani.abs_sigmoid_sub_indicator_le` measures the error against a step function.
-/

public section

namespace Real

/-- The logistic function is bounded by the exponential: `Real.sigmoid x ≤ Real.exp x`. -/
@[bound]
lemma sigmoid_le_exp (x : ℝ) : sigmoid x ≤ exp x := by
  calc sigmoid x = (1 + exp (-x))⁻¹ := sigmoid_def x
    _ ≤ (exp (-x))⁻¹ := inv_anti₀ (exp_pos _) (le_add_of_nonneg_left zero_le_one)
    _ = exp x := by rw [← exp_neg, neg_neg]

end Real

namespace EpsilonEridani

open Real Set

/-- The error between the scaled sigmoid and a step at `R` is bounded by an exponential
in the distance to the step. -/
lemma abs_sigmoid_sub_indicator_le (R a r : ℝ) :
    |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => (1 : ℝ)) r| ≤
      exp (-(|r - R| / a)) := by
  by_cases hr : r ≤ R
  · have hs : sigmoid ((R - r) / a) - 1 ≤ 0 := by
      linarith [sigmoid_lt_one ((R - r) / a)]
    calc
      _ = sigmoid ((r - R) / a) := by
        rw [indicator_of_mem hr, abs_of_nonpos hs, ← neg_sub, ← sigmoid_neg, ← neg_div,
          neg_sub, neg_neg]
      _ ≤ _ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_div, neg_neg]
        exact sigmoid_le_exp _
  · rw [indicator_of_notMem hr, sub_zero, abs_of_pos (sigmoid_pos _),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hr)), ← neg_div, neg_sub]
    exact sigmoid_le_exp _

end EpsilonEridani
