/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparing real powers as `x → 0⁺`

For real exponents `a ≤ b`, the power `x ^ b` is no larger than `x ^ a` on `(0, 1]`, and for
`a < b` it is negligible against it as `x → 0⁺`. Mathlib states the first comparison along
`𝓝[≥] 0` (`Asymptotics.IsBigO.rpow_rpow_nhdsGE_zero_of_le`), where the value `0 ^ 0 = 1` forces a
side condition at `b = 0`; along `𝓝[>] 0` the point `x = 0` is excluded and no side condition is
needed. These are the comparisons by which a power-counting estimate in a small positive
parameter is weakened to a lower power or shown to be subleading.

* `Asymptotics.IsBigO.rpow_rpow_nhdsGT_zero_of_le`: if `a ≤ b`, then `x ^ b = O(x ^ a)` as
  `x → 0⁺`.
* `Asymptotics.IsLittleO.rpow_rpow_nhdsGT_zero_of_lt`: if `a < b`, then `x ^ b = o(x ^ a)` as
  `x → 0⁺`.
* `Asymptotics.IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le` and
  `Asymptotics.IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt`: the same comparisons
  with both powers multiplied by a constant `c`.
-/

public section

open Filter Topology Set

namespace Asymptotics

/-- If `a ≤ b`, then `x ^ b = O(x ^ a)` as `x → 0⁺`. Unlike
`Asymptotics.IsBigO.rpow_rpow_nhdsGE_zero_of_le`, no condition is needed at `b = 0`, since the
point `x = 0` is excluded. -/
theorem IsBigO.rpow_rpow_nhdsGT_zero_of_le {a b : ℝ} (h : a ≤ b) :
    (· ^ b : ℝ → ℝ) =O[𝓝[>] 0] (· ^ a) :=
  .of_bound' <| mem_of_superset (Ioc_mem_nhdsGT one_pos) fun x hx ↦ by
    simpa [Real.abs_rpow_of_nonneg hx.1.le, abs_of_pos hx.1]
      using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 h

/-- If `a < b`, then `x ^ b = o(x ^ a)` as `x → 0⁺`: the ratio `x ^ (b - a)` tends to zero. -/
theorem IsLittleO.rpow_rpow_nhdsGT_zero_of_lt {a b : ℝ} (h : a < b) :
    (· ^ b : ℝ → ℝ) =o[𝓝[>] 0] (· ^ a) := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := eventually_mem_nhdsWithin
  rw [isLittleO_iff_tendsto' (hpos.mono fun x hx h0 => absurd h0 (Real.rpow_pos_of_pos hx a).ne')]
  exact (TauCeti.tendsto_rpow_nhdsGT_zero (sub_pos.2 h)).congr'
    (hpos.mono fun x hx => Real.rpow_sub hx b a)

/-- If `a ≤ b`, then `c * x ^ b = O(c * x ^ a)` as `x → 0⁺`, for any constant `c`. -/
theorem IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le (c : ℝ) {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => c * x ^ b) =O[𝓝[>] 0] fun x => c * x ^ a :=
  (isBigO_refl (fun _ => c) _).mul (rpow_rpow_nhdsGT_zero_of_le h)

/-- If `a < b`, then `c * x ^ b = o(c * x ^ a)` as `x → 0⁺`, for any constant `c`. -/
theorem IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt (c : ℝ) {a b : ℝ} (h : a < b) :
    (fun x : ℝ => c * x ^ b) =o[𝓝[>] 0] fun x => c * x ^ a :=
  (isBigO_refl (fun _ => c) _).mul_isLittleO (rpow_rpow_nhdsGT_zero_of_lt h)

end Asymptotics
