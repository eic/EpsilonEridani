/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic

/-!
# Smoothness of the real digamma function

Tau Ceti defines the real digamma function `ψ = Γ'/Γ` (`Real.digamma`) and proves that it is
differentiable away from its poles `0, -1, -2, …` and smooth on the positive axis. This file adds
smoothness at every regular real point.

## Main statements

* `Real.contDiffAt_digamma`: `ψ` is smooth, indeed analytic, away from `0, -1, -2, …`.
-/

public section

namespace Real

/-- The real digamma function is continuously differentiable to every order, analyticity included,
at every real point other than its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem contDiffAt_digamma {n : WithTop ℕ∞} {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    ContDiffAt ℝ n digamma x := by
  have h : ContDiffAt ℂ n Complex.digamma x :=
    (Complex.analyticAt_digamma fun m hm ↦ hx m (by exact_mod_cast hm)).contDiffAt
  simpa using h.real_of_complex

end Real
