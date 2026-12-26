/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cancelling a constant factor from a derivative

`HasDerivAt.const_mul` multiplies a function and its derivative by a constant. For a nonzero
constant of a normed division algebra this can be undone.

* `EpsilonEridani.hasDerivAt_const_mul_const_mul_iff`: for `c ≠ 0`, `y ↦ c * u y` has derivative
  `c * u'` at `x` if and only if `u` has derivative `u'` at `x`.
-/

public section

namespace EpsilonEridani

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝔸 : Type*} [NormedDivisionRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {c u' : 𝔸} {u : 𝕜 → 𝔸} {x : 𝕜}

/-- A nonzero constant factor cancels from a derivative statement: for `c ≠ 0`, the function
`y ↦ c * u y` has derivative `c * u'` at `x` if and only if `u` has derivative `u'` at `x`. -/
theorem hasDerivAt_const_mul_const_mul_iff (hc : c ≠ 0) :
    HasDerivAt (fun y => c * u y) (c * u') x ↔ HasDerivAt u u' x :=
  ⟨fun h => by simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹, fun h => h.const_mul c⟩

end EpsilonEridani
