/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic

/-!
# Extensions for the real Gamma and digamma functions

Tau Ceti defines the real digamma function `ψ = Γ'/Γ` (`Real.digamma`) and proves that it is
differentiable away from its poles `0, -1, -2, …` and smooth on the positive axis. This file adds
smoothness at every regular real point, and the chain rule for `log Γ`.

## Main statements

* `Real.contDiffAt_digamma`: `ψ` is smooth, indeed analytic, away from `0, -1, -2, …`.
* `HasDerivAt.log_Gamma`: the derivative of `log Γ(f(x))` is `f'(x) ψ(f(x))`.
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

/-- The chain rule for `log Γ` on the real line: if `f` has derivative `f'` at `x` and `f x` is not
a pole `0, -1, -2, …`, then `log Γ(f)` has derivative `f' ψ(f x)` at `x`. -/
theorem _root_.HasDerivAt.log_Gamma {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : ∀ m : ℕ, f x ≠ -(m : ℝ)) :
    HasDerivAt (fun y ↦ log (Gamma (f y))) (f' * digamma (f x)) x :=
  ((hasDerivAt_log_Gamma hx).comp x hf).congr_deriv (mul_comm _ _)

end Real
