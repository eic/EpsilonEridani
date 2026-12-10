/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A fourth-order upper bound for the cosine

Mathlib proves the second-order lower bound `1 - x ^ 2 / 2 ≤ cos x` for every real `x`
(`Real.one_sub_sq_div_two_le_cos`). This file proves the matching upper bound by the Taylor
polynomial of degree four,

  `cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`,

also for every real `x` (`Real.cos_le_one_sub_sq_div_two_add_pow_four_div`). Together the two
bounds pin `cos x - (1 - x ^ 2 / 2)` between `0` and `x ^ 4 / 24` on the whole line, which is what
turns an average of `cos (x f θ)` over `θ` into a second-order expansion in `x` with an explicit
quartic remainder.

The proof is adapted from the private lemma `cos_le_taylor` of PhyslibAlpha
(`PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/LongChainMonotonicity.lean`, by
Eduardo Nava-Hernandez), which proves the bound for `x ≥ 0` by the monotonicity of the gap; it is
extended here to every real `x` by evenness (`wlog`).
-/

public section

namespace Real

/-- The cosine lies below its Taylor polynomial of degree four: `cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`
for every real `x`. The constant `24` is optimal. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div (x : ℝ) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x
  · have h := this (-x) (by linarith)
    rwa [cos_neg, even_two.neg_pow, (by decide : Even 4).neg_pow] at h
  -- The gap `f` vanishes at `0` and its derivative `sin t - (t - t ^ 3 / 6)` is non-negative
  -- for `t ≥ 0` (`Real.sin_ge_sub_cube`), so `f` is monotone on `[0, ∞)`.
  let f (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hderiv (t : ℝ) : deriv f t = sin t - (t - t ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [hderiv]
    linarith [sin_ge_sub_cube (le_of_lt ht)]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  norm_num [f] at h0
  linarith

end Real
