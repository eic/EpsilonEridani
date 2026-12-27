/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Circle extensions

Extensions to `Mathlib.Analysis.Complex.Circle`: the phase `t ↦ Circle.exp (t * c)` has a limit
as `t → ∞` only when it is constant, `Circle.tendsto_exp_mul_atTop_iff`, the quarter turns
`Circle.exp (± π / 2)` are not `1`, `Circle.exp_pi_div_two_ne_one` and
`Circle.exp_neg_pi_div_two_ne_one`, and the phases of the values of a linear form on the sides of a
triangle multiply to `1`, `Circle.exp_mul_exp_mul_exp_eq_one`.
-/

public section

open Filter Topology

namespace Circle

/-- The quarter turn `exp(i π / 2)` is not `1`. -/
theorem exp_pi_div_two_ne_one : exp (Real.pi / 2) ≠ 1 := by
  intro h
  apply exp_pi_ne_one
  rw [← add_halves Real.pi, exp_add, h, mul_one]

/-- The quarter turn `exp(-i π / 2)` is not `1`. -/
theorem exp_neg_pi_div_two_ne_one : exp (-(Real.pi / 2)) ≠ 1 := by
  rw [exp_neg, inv_ne_one]
  exact exp_pi_div_two_ne_one

/-- The phase `t ↦ exp(i t c)` tends to `a` as `t → ∞` exactly when `c = 0` and `a = 1`. -/
theorem tendsto_exp_mul_atTop_iff {c : ℝ} {a : Circle} :
    Tendsto (fun t : ℝ => exp (t * c)) atTop (𝓝 a) ↔ c = 0 ∧ a = 1 := by
  refine ⟨fun h => ?_, fun ⟨hc, ha⟩ => by simp [hc, ha]⟩
  obtain rfl : c = 0 := by
    by_contra hc
    -- Shifting `t` by `π / c` multiplies the phase by `exp π`.
    have hshift : Tendsto (fun t : ℝ => exp (t * c) * exp Real.pi) atTop (𝓝 a) := by
      refine (h.comp (tendsto_atTop_add_const_right atTop (Real.pi / c) tendsto_id)).congr
        fun t => ?_
      simp [add_mul, div_mul_cancel₀ _ hc, exp_add]
    exact exp_pi_ne_one (mul_eq_left.1 (tendsto_nhds_unique (h.mul_const _) hshift))
  simp only [mul_zero, exp_zero] at h
  exact ⟨rfl, tendsto_nhds_unique h tendsto_const_nhds⟩

/-- The phases `exp(-i ℓ g (b - a))` of a linear form `g` on the sides of a triangle multiply to
`1`. -/
theorem exp_mul_exp_mul_exp_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Module.Dual ℝ V) (ℓ : ℝ) (a b c : V) :
    exp (-(g (b - a) * ℓ)) * exp (-(g (c - b) * ℓ)) * exp (-(g (a - c) * ℓ)) = 1 := by
  rw [← exp_add, ← exp_add, ← exp_zero]
  congr 1
  simp only [map_sub]
  ring

end Circle
