/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Smoothness and strict concavity of the real digamma function

Tau Ceti defines the real digamma function `ψ = Γ'/Γ` (`Real.digamma`) and proves that it is
differentiable away from its poles `0, -1, -2, …`, smooth on the positive axis, and that its
derivative is antitone there. This file adds smoothness at every regular real point and the strict
form of the monotonicity: `ψ'` is strictly decreasing on `(0, ∞)`, so `ψ` is strictly concave
there.

## Main statements

* `Real.contDiffAt_digamma`: `ψ` is smooth, indeed analytic, away from `0, -1, -2, …`.
* `Real.strictAntiOn_deriv_digamma`: `ψ'` is strictly decreasing on `(0, ∞)`.
* `Real.strictConcaveOn_digamma`: `ψ` is strictly concave on `(0, ∞)`.
-/

public section

open Set

namespace Real

/-- The real digamma function is continuously differentiable to every order, analyticity included,
at every real point other than its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem contDiffAt_digamma {n : WithTop ℕ∞} {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    ContDiffAt ℝ n digamma x := by
  have h : ContDiffAt ℂ n Complex.digamma x :=
    (Complex.analyticAt_digamma fun m hm ↦ hx m (by exact_mod_cast hm)).contDiffAt
  simpa using h.real_of_complex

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
