/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cancelling a constant factor from a derivative

`HasDerivWithinAt.const_mul` multiplies a function and its derivative by a constant. For a constant
that is a unit of the normed algebra this can be undone.

* `EpsilonEridani.hasDerivWithinAt_const_mul_const_mul_iff`: for a unit `c`, `y ↦ c * u y` has
  derivative `c * u'` within `s` at `x` if and only if `u` has derivative `u'` within `s` at `x`.
-/

public section

namespace EpsilonEridani

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {c u' : 𝔸} {u : 𝕜 → 𝔸} {s : Set 𝕜} {x : 𝕜}

/-- A constant factor that is a unit cancels from a derivative statement: the function
`y ↦ c * u y` has derivative `c * u'` within `s` at `x` if and only if `u` has derivative `u'`
within `s` at `x`. In a division ring the condition on `c` is `c ≠ 0`. -/
@[simp]
theorem hasDerivWithinAt_const_mul_const_mul_iff (hc : IsUnit c) :
    HasDerivWithinAt (fun y => c * u y) (c * u') s x ↔ HasDerivWithinAt u u' s x := by
  obtain ⟨c, rfl⟩ := hc
  refine ⟨fun h => ?_, fun h => h.const_mul (c : 𝔸)⟩
  simpa only [Units.inv_mul_cancel_left] using h.const_mul (↑c⁻¹ : 𝔸)

end EpsilonEridani
