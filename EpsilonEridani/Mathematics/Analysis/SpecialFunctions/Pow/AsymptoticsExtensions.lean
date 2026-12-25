/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparing powers and powers of logarithms as `x → 0⁺`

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
* `EpsilonEridani.isTheta_sum_const_mul_rpow_of_strict_min`: a finite sum has the order of its
  unique dominant term.
* `Real.rpow_add_eventuallyEq_nhdsGT_zero`: `x ^ (a + b) = x ^ a * x ^ b` eventually as `x → 0⁺`,
  with no positivity hypothesis; `Real.rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero` and
  `Real.const_mul_rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero` for products of power-law
  bounds, and `Real.const_mul_rpow_mul_const_mul_rpow_eventuallyEq_sq_nhdsGT_zero` when the two
  constants agree.
* `Asymptotics.IsTheta.inv_rpow_neg_nhdsGT_zero`: if `f x ≍ x ^ (-r)` as `x → 0⁺`, then
  `(f x)⁻¹ ≍ x ^ r`.
* `Asymptotics.isBigO_rpow_rpow_nhdsGT_zero_iff` and
  `Asymptotics.isBigO_const_mul_rpow_const_mul_rpow_nhdsGT_zero_iff`: conversely, `x ^ b = O(x ^ a)`
  only if `a ≤ b`, and likewise `c * x ^ b = O(d * x ^ a)` for nonzero constants `c` and `d`, so
  the exponent of a power-law bound is determined by the bound.

This file also compares the gauge functions `x ^ n |log x| ^ m` (`n m : ℕ`) as `x → 0⁺`, in
which the remainder of an expansion in a small positive parameter is measured when its terms carry
powers of a logarithm. They are ordered lexicographically: a higher power of `x` beats every power
of the logarithm, and at a fixed power of `x` a lower power of `|log x|` is smaller.

* `Real.tendsto_abs_log_nhdsGT_zero`: `|log x| → ∞` as `x → 0⁺`.
* `Asymptotics.isBigO_pow_mul_abs_log_pow_nhdsGT_zero`: the gauge functions are monotone in both
  exponents.
* `Asymptotics.isLittleO_pow_mul_abs_log_pow_nhdsGT_zero`:
  `x ^ n' |log x| ^ m' = o(x ^ n |log x| ^ m)` whenever `n < n'`, or `n = n'` and `m' < m`.
* `Asymptotics.eventually_pow_mul_abs_log_pow_ne_zero_nhdsGT_zero`: the gauge functions do not
  vanish near `0⁺`.
-/

public section

open Filter Topology Set

namespace Real

/-- `|log x|` tends to infinity as `x → 0⁺`. -/
theorem tendsto_abs_log_nhdsGT_zero : Tendsto (fun x : ℝ => |log x|) (𝓝[>] 0) atTop :=
  tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero

/-- `x ^ (a + b) = x ^ a * x ^ b` eventually as `x → 0⁺`: along `𝓝[>] 0` the positivity
hypothesis of `Real.rpow_add` holds eventually. -/
theorem rpow_add_eventuallyEq_nhdsGT_zero (a b : ℝ) :
    (fun x : ℝ => x ^ (a + b)) =ᶠ[𝓝[>] 0] fun x => x ^ a * x ^ b := by
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact rpow_add hx a b

/-- `x ^ a * (c * x ^ b) = c * x ^ (a + b)` eventually as `x → 0⁺`: a power-law bound
`c * x ^ b` multiplied by the power `x ^ a`. -/
theorem rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero (c a b : ℝ) :
    (fun x : ℝ => x ^ a * (c * x ^ b)) =ᶠ[𝓝[>] 0] fun x => c * x ^ (a + b) := by
  filter_upwards [rpow_add_eventuallyEq_nhdsGT_zero a b] with x h
  rw [h, mul_left_comm]

/-- `c * x ^ a * (d * x ^ b) = c * d * x ^ (a + b)` eventually as `x → 0⁺`: the product of two
power-law bounds. -/
theorem const_mul_rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero (c d a b : ℝ) :
    (fun x : ℝ => c * x ^ a * (d * x ^ b)) =ᶠ[𝓝[>] 0] fun x => c * d * x ^ (a + b) := by
  filter_upwards [rpow_add_eventuallyEq_nhdsGT_zero a b] with x h
  rw [h]
  ring

/-- `c * x ^ a * (c * x ^ b) = c ^ 2 * x ^ (a + b)` eventually as `x → 0⁺`: the product of two
power-law bounds with the same constant. -/
theorem const_mul_rpow_mul_const_mul_rpow_eventuallyEq_sq_nhdsGT_zero (c a b : ℝ) :
    (fun x : ℝ => c * x ^ a * (c * x ^ b)) =ᶠ[𝓝[>] 0] fun x => c ^ 2 * x ^ (a + b) := by
  simpa only [← sq] using const_mul_rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero c c a b

end Real

namespace Asymptotics

/-- If `a ≤ b`, then `x ^ b = O(x ^ a)` as `x → 0⁺`. Unlike
`Asymptotics.IsBigO.rpow_rpow_nhdsGE_zero_of_le`, no condition is needed at `b = 0`, since the
point `x = 0` is excluded. -/
theorem IsBigO.rpow_rpow_nhdsGT_zero_of_le {a b : ℝ} (h : a ≤ b) :
    (· ^ b : ℝ → ℝ) =O[𝓝[>] 0] (· ^ a) :=
  .of_bound' <| mem_of_superset (Ioc_mem_nhdsGT one_pos) fun x hx ↦ by
    simpa [Real.abs_rpow_of_nonneg hx.1.le, abs_of_pos hx.1]
      using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 h

/-- If `f x ≍ x ^ (-r)` as `x → 0⁺`, then `(f x)⁻¹ ≍ x ^ r`. -/
theorem IsTheta.inv_rpow_neg_nhdsGT_zero {𝕜 : Type*} [NormedField 𝕜] {f : ℝ → 𝕜} {r : ℝ}
    (h : f =Θ[𝓝[>] 0] fun x => x ^ (-r)) : (fun x => (f x)⁻¹) =Θ[𝓝[>] 0] fun x => x ^ r :=
  h.inv.trans_eventuallyEq <| by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.rpow_neg hx.le, inv_inv]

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

/-- `x ^ b = O(x ^ a)` as `x → 0⁺` exactly when `a ≤ b`: a power is bounded near `0⁺` by the
powers with exponents at most its own, and by no others. -/
theorem isBigO_rpow_rpow_nhdsGT_zero_iff {a b : ℝ} :
    (· ^ b : ℝ → ℝ) =O[𝓝[>] 0] (· ^ a) ↔ a ≤ b := by
  refine ⟨fun h => le_of_not_gt fun hba => ?_, IsBigO.rpow_rpow_nhdsGT_zero_of_le⟩
  refine isLittleO_irrefl (Eventually.frequently ?_)
    (h.trans_isLittleO (IsLittleO.rpow_rpow_nhdsGT_zero_of_lt hba))
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (Real.rpow_pos_of_pos hx b).ne'

/-- For nonzero constants `c` and `d`, `c * x ^ b = O(d * x ^ a)` as `x → 0⁺` exactly when
`a ≤ b`: the constants do not affect the comparison. -/
theorem isBigO_const_mul_rpow_const_mul_rpow_nhdsGT_zero_iff {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    {a b : ℝ} :
    (fun x : ℝ => c * x ^ b) =O[𝓝[>] 0] (fun x => d * x ^ a) ↔ a ≤ b := by
  rw [isBigO_const_mul_left_iff hc, isBigO_const_mul_right_iff hd,
    isBigO_rpow_rpow_nhdsGT_zero_iff]

/-! ### The gauge functions `x ^ n |log x| ^ m` near `0⁺` -/

section LogGauge

open Real

/-- At a fixed power of `x`, fewer powers of the logarithm are asymptotically smaller as `x → 0⁺`:
`x ^ n |log x| ^ m' = o(x ^ n |log x| ^ m)` for `m' < m`. -/
theorem isLittleO_pow_mul_abs_log_pow_nhdsGT_zero_of_lt_right (n : ℕ) {m m' : ℕ}
    (hm : m' < m) :
    (fun x : ℝ => x ^ n * |log x| ^ m') =o[𝓝[>] 0] fun x => x ^ n * |log x| ^ m :=
  (isBigO_refl (fun x : ℝ => x ^ n) _).mul_isLittleO
    ((isLittleO_pow_pow_atTop_of_lt hm).comp_tendsto tendsto_abs_log_nhdsGT_zero)

/-- The gauge functions are monotone near `0⁺`: `x ^ n' |log x| ^ m = O(x ^ n |log x| ^ m')` when
`n ≤ n'` and `m ≤ m'`. -/
theorem isBigO_pow_mul_abs_log_pow_nhdsGT_zero {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    (fun x : ℝ => x ^ n' * |log x| ^ m) =O[𝓝[>] 0] fun x => x ^ n * |log x| ^ m' := by
  refine IsBigO.mul ?_ ?_
  · simpa only [rpow_natCast] using IsBigO.rpow_rpow_nhdsGT_zero_of_le (Nat.cast_le.2 hn)
  · rcases hm.eq_or_lt with rfl | hm
    · exact isBigO_refl _ _
    · exact (isLittleO_pow_pow_atTop_of_lt hm).isBigO.comp_tendsto tendsto_abs_log_nhdsGT_zero

/-- A higher power of `x` beats every power of the logarithm as `x → 0⁺`:
`x ^ n' |log x| ^ m' = o(x ^ n |log x| ^ m)` for `n < n'`, whatever `m` and `m'` are. -/
theorem isLittleO_pow_mul_abs_log_pow_nhdsGT_zero_of_lt_left {n n' : ℕ} (hn : n < n')
    (m m' : ℕ) :
    (fun x : ℝ => x ^ n' * |log x| ^ m') =o[𝓝[>] 0] fun x => x ^ n * |log x| ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  -- `x |log x| ^ m' → 0`, from Mathlib's `|log x| ^ m' = o(x⁻¹)`.
  have hlog : (fun x : ℝ => x * |log x| ^ m') =o[𝓝[>] 0] fun _ => (1 : ℝ) := by
    refine ((isBigO_refl (fun x : ℝ => x) _).mul_isLittleO
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (m' : ℝ) (s := -1) (by norm_num))).congr' ?_ ?_
    · exact Eventually.of_forall fun x => by simp [rpow_natCast]
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [rpow_neg_one, mul_inv_cancel₀ hx.ne']
  -- The remaining power `x ^ k`, `n' = n + k + 1`, is bounded near `0`.
  have hpow : (fun x : ℝ => x ^ k) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((continuous_pow _).tendsto' 0 _ rfl).isBigO_one ℝ |>.mono nhdsWithin_le_nhds
  have hsmall := (isBigO_pow_mul_abs_log_pow_nhdsGT_zero (n := n) le_rfl
    (Nat.zero_le m)).mul_isLittleO (hpow.mul_isLittleO hlog)
  exact hsmall.congr (fun x => by ring) fun x => by simp

/-- **The gauge functions are ordered lexicographically near `0⁺`.**
`x ^ n' |log x| ^ m' = o(x ^ n |log x| ^ m)` whenever `n < n'`, or `n = n'` and `m' < m`. -/
theorem isLittleO_pow_mul_abs_log_pow_nhdsGT_zero {n n' m m' : ℕ}
    (h : n < n' ∨ n = n' ∧ m' < m) :
    (fun x : ℝ => x ^ n' * |log x| ^ m') =o[𝓝[>] 0] fun x => x ^ n * |log x| ^ m := by
  rcases h with hn | ⟨rfl, hm⟩
  · exact isLittleO_pow_mul_abs_log_pow_nhdsGT_zero_of_lt_left hn m m'
  · exact isLittleO_pow_mul_abs_log_pow_nhdsGT_zero_of_lt_right n hm

/-- The gauge functions do not vanish near `0⁺`. -/
theorem eventually_pow_mul_abs_log_pow_ne_zero_nhdsGT_zero (n m : ℕ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ n * |log x| ^ m ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, tendsto_abs_log_nhdsGT_zero.eventually_ge_atTop 1]
    with x (hx : 0 < x) hlog
  positivity

end LogGauge

end Asymptotics

namespace EpsilonEridani

open Asymptotics

/-- If one summand has strictly smaller power than the others as `x → 0⁺`, its exact
order is also the order of the finite sum. -/
theorem isTheta_sum_const_mul_rpow_of_strict_min {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] {S : Finset ι} {f : ι → ℝ → E} {a : ι → ℝ} {c : ℝ} {i : ι} (hi : i ∈ S)
    (hmin : ∀ j ∈ S.erase i, a i < a j) (hdom : f i =Θ[𝓝[>] 0] fun x => c * x ^ a i)
    (hO : ∀ j ∈ S.erase i, f j =O[𝓝[>] 0] fun x => c * x ^ a j) :
    (∑ j ∈ S, f j) =Θ[𝓝[>] 0] fun x => c * x ^ a i := by
  have hr : (∑ j ∈ S.erase i, f j) =o[𝓝[>] 0] fun x => c * x ^ a i :=
    IsLittleO.sum fun j hj => (hO j hj).trans_isLittleO
      (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt c (hmin j hj))
  rw [← Finset.add_sum_erase S f hi]
  exact hdom.add_isLittleO hr

end EpsilonEridani
