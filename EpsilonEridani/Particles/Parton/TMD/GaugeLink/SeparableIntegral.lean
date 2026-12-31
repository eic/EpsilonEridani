/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Segment integrals for separable gauge potentials

The link `GaugeLink.ofSeparable` is the exponential of the negative segment integral
when the scalar profile is interval-integrable between the longitudinal endpoint values
and has the given continuous primitive, with the derivative prescribed in the interior.
-/

public section

namespace EpsilonEridani.Particles.Parton.TMD.GaugeLink

open MeasureTheory

/-- The link of a separable potential is its Abelian Wilson phase along the straight segment,
including segments on which the longitudinal linear form `f` is constant. The scalar profile
must be interval-integrable between `f a` and `f b`, with a continuous primitive `Ψ` whose
derivative agrees with the profile in the interior. -/
theorem ofSeparable_apply_eq_exp_neg_integral {V : Type*} [AddCommGroup V] [Module ℝ V]
    {φ Ψ : ℝ → ℝ} (f g : Module.Dual ℝ V) (a b : V)
    (hcont : ContinuousOn Ψ (Set.uIcc (f a) (f b)))
    (hΨ : ∀ t ∈ Set.uIoo (f a) (f b), HasDerivAt Ψ (φ t) t)
    (hφ : IntervalIntegrable φ volume (f a) (f b)) :
    ofSeparable φ Ψ f g a b = Circle.exp (-(∫ t in (0 : ℝ)..1,
      g (b - a) * φ (f (a + t • (b - a))))) := by
  rw [ofSeparable_apply, intervalIntegral.integral_const_mul]
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  split_ifs with h
  · simp [← h]
  · have hd : f b - f a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hFTC : ∫ t in f a..f b, φ t = Ψ (f b) - Ψ (f a) := by
      rcases le_total (f a) (f b) with hab | hba
      · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
          (by simpa only [Set.uIcc_of_le hab] using hcont)
          (by simpa only [Set.uIoo_of_le hab] using hΨ) hφ
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          hba (by simpa only [Set.uIcc_of_ge hba] using hcont)
          (by simpa only [Set.uIoo_of_ge hba] using hΨ) hφ.symm, neg_sub]
    have hAffine := intervalIntegral.mul_integral_comp_add_mul (f := φ) (a := 0) (b := 1)
      (f b - f a) (f a)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, hFTC] at hAffine
    simp_rw [mul_comm _ (f b - f a)]
    rw [← hAffine, mul_div_assoc, mul_div_cancel_left₀ _ hd]

end EpsilonEridani.Particles.Parton.TMD.GaugeLink
