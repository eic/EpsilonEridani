/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Topology

/-!
# The square of a nonconstant first-order trigonometric polynomial

The square of `k + p cos φ + q sin φ`, with `p` and `q` not both zero, differs from every
trigonometric polynomial `k' + p' cos φ + q' sin φ` of first order at almost every angle `φ`.

The difference is an analytic function of `φ`. If it vanished identically, its mean at `φ` and
`φ + π` would give `(p cos φ + q sin φ)² = k' - k²` for all `φ`, which forces `p = q = 0`.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- The two coefficients `a b - c d` and `a d + c b` have square sum `(a² + c²) (b² + d²)`, so they
do not both vanish for nonzero `a` and `b`. -/
theorem mul_sub_mul_ne_zero_or_mul_add_mul_ne_zero {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b - c * d ≠ 0 ∨ a * d + c * b ≠ 0 := by
  by_contra! h
  have : a ^ 2 * b ^ 2 + (a * d) ^ 2 + (c * b) ^ 2 + (c * d) ^ 2 = 0 := by
    linear_combination (a * b - c * d) * h.1 + (a * d + c * b) * h.2
  have := mul_pos (pow_pos (abs_pos.2 ha) 2) (pow_pos (abs_pos.2 hb) 2)
  rw [sq_abs, sq_abs] at this
  nlinarith [sq_nonneg (a * d), sq_nonneg (c * b), sq_nonneg (c * d)]

/-- For `p` and `q` not both zero, `(k + p cos φ + q sin φ)² ≠ k' + p' cos φ + q' sin φ` for almost
every `φ`. -/
theorem ae_sq_add_mul_cos_add_mul_sin_ne {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (k k' p' q' : ℝ) :
    ∀ᵐ φ : ℝ, (k + p * Real.cos φ + q * Real.sin φ) ^ 2 ≠
      k' + p' * Real.cos φ + q' * Real.sin φ := by
  let h (φ : ℝ) : ℝ := (k + p * Real.cos φ + q * Real.sin φ) ^ 2 -
      (k' + p' * Real.cos φ + q' * Real.sin φ)
  have hh : AnalyticOnNhd ℝ h Set.univ := fun x _ => by fun_prop
  have hx : ∃ x, h x ≠ 0 := by
    by_contra! H
    have h0 := H 0
    have h1 := H Real.pi
    have h2 := H (Real.pi / 2)
    have h3 := H (-(Real.pi / 2))
    have h4 := H (Real.pi / 4)
    have h5 := H (Real.pi / 4 + Real.pi)
    simp only [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg, Real.cos_zero,
      Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four] at h0 h1 h2 h3 h4 h5
    have hs : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e1 : p ^ 2 + k ^ 2 = k' := by linear_combination (h0 + h1) / 2
    have e2 : q ^ 2 + k ^ 2 = k' := by linear_combination (h2 + h3) / 2
    have e3 : (p + q) ^ 2 / 2 + k ^ 2 = k' := by
      linear_combination (h4 + h5) / 2 - (p + q) ^ 2 / 4 * hs
    have e4 : p * q = 0 := by linear_combination e3 - (e1 + e2) / 2
    have e5 : p ^ 2 = q ^ 2 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 e4 with h | h <;> simp_all
  obtain ⟨x, hx⟩ := hx
  have := hh.preimage_zero_mem_codiscrete hx
  have h2 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ this
  rw [Measure.restrict_univ] at h2
  filter_upwards [h2] with φ hφ heq
  exact hφ (sub_eq_zero.2 heq)

end EpsilonEridani
