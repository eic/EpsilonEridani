/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The first-order limit of an exponential with a differentiable exponent

If `f` vanishes at `x` and has derivative `f'` there, then `(exp (f (x + t)) - 1) / t` tends to `f'`
as `t → 0`. The case `f t = a t`, `x = 0` is Tau Ceti's `Real.tendsto_exp_mul_sub_one_div`.

## Main statements

* `HasDerivAt.tendsto_exp_sub_one_div`: the limit along the punctured neighbourhood of `0`.
-/

public section

open Filter Real
open scoped Topology

namespace EpsilonEridani

/-- If `f x = 0` and `f` has derivative `f'` at `x`, then `(exp (f (x + t)) - 1) / t → f'` as
`t → 0` with `t ≠ 0`. -/
theorem _root_.HasDerivAt.tendsto_exp_sub_one_div {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x = 0) : Tendsto (fun t ↦ (exp (f (x + t)) - 1) / t) (𝓝[≠] 0) (𝓝 f') := by
  simpa [hx, div_eq_inv_mul] using hf.exp.tendsto_slope_zero

end EpsilonEridani
