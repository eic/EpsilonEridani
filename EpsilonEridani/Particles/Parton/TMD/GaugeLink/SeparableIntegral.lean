/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Segment integrals for separable gauge potentials

The link `GaugeLink.ofSeparable` is the exponential of the negative segment integral
when the scalar profile has the given antiderivative.
-/

public section

namespace EpsilonEridani.Particles.Parton.TMD.GaugeLink

open MeasureTheory

/-- The link of a separable potential is its Abelian Wilson phase along the straight segment,
including segments on which the longitudinal linear form `f` is constant. -/
theorem ofSeparable_apply_eq_exp_integral {V : Type*} [AddCommGroup V] [Module ℝ V]
    {φ Ψ : ℝ → ℝ} (f g : Module.Dual ℝ V) (a b : V)
    (hΨ : ∀ t, HasDerivAt Ψ (φ t) t) (hφ : IntervalIntegrable φ volume (f a) (f b)) :
    ofSeparable φ Ψ f g a b = Circle.exp (-(∫ t in (0 : ℝ)..1,
      g (b - a) * φ (f (a + t • (b - a))))) := by
  rw [ofSeparable_apply, intervalIntegral.integral_const_mul]
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  split_ifs with h
  · simp [← h]
  · have hd : f b - f a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp_rw [mul_comm _ (f b - f a)]
    rw [intervalIntegral.integral_comp_add_mul φ hd]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΨ t) hφ]
    simp [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc]

end EpsilonEridani.Particles.Parton.TMD.GaugeLink
