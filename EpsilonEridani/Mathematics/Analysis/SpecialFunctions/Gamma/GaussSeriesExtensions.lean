/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Strict concavity of the real digamma function

Tau Ceti derives from Gauss' series `ψ'(x) = ∑ₙ 1 / (x + n)²` that the derivative of the real
digamma function `ψ = Γ'/Γ` (`Real.digamma`) is antitone on the positive axis. This file adds the
strict form of the monotonicity: `ψ'` is strictly decreasing on `(0, ∞)`, so `ψ` is strictly
concave there.

## Main statements

* `Real.strictAntiOn_deriv_digamma`: `ψ'` is strictly decreasing on `(0, ∞)`.
* `Real.strictConcaveOn_digamma`: `ψ` is strictly concave on `(0, ∞)`.
-/

public section

open Set

namespace Real

/-- The derivative of the real digamma function (trigamma) is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_deriv_digamma : StrictAntiOn (deriv digamma) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  -- Every term of Gauss' series `ψ'(x) = ∑ₙ 1 / (x + n)²` decreases, the zeroth one strictly.
  refine hasSum_lt (i := 0) (fun n ↦ ?_) ?_ (hasSum_deriv_digamma (ne_neg_natCast_of_pos hy))
    (hasSum_deriv_digamma (ne_neg_natCast_of_pos hx))
  · gcongr
  · gcongr

/-- The real digamma function is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_digamma : StrictConcaveOn ℝ (Ioi 0) digamma := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) (fun x hx ↦ ?_) ?_
  · exact (differentiableAt_digamma
      (ne_neg_natCast_of_pos hx)).continuousAt.continuousWithinAt
  · simpa using strictAntiOn_deriv_digamma

end Real
