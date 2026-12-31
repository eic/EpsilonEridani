/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval integrals of reciprocal affine functions

The two-denominator Feynman identity expresses the reciprocal of a product as an integral
of the squared reciprocal along the segment between the two denominators. The integrals of the
squared reciprocal use TauCeti's `Real.integral_one_div_add_sq` for the evaluation away from the
pole. With a factor `s` in the numerator (`integral_div_sq_sub`) the integral contains a logarithm.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set

open scoped Interval

/-- The integral of the squared reciprocal of `c - s` on an interval avoiding `c`. -/
theorem integral_inv_sq_sub {a b c : ℝ} (h : c ∉ [[a, b]]) :
    (∫ s in a..b, ((c - s) ^ 2)⁻¹) = (c - b)⁻¹ - (c - a)⁻¹ := by
  have hzero : (0 : ℝ) ∉ [[c - b, c - a]] := by
    intro hz
    have hanti : Antitone (fun s : ℝ => c - s) := fun _ _ hst => sub_le_sub_left hst c
    apply h
    simpa only [sub_zero, sub_sub_cancel, uIcc_comm b a] using hanti.image_uIcc_subset ⟨0, hz, rfl⟩
  have hend : (c - b) + (b - a) = c - a := by ring
  have hint := Real.integral_one_div_add_sq (a := c - b) (b := b - a) (by rwa [hend])
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => (s ^ 2)⁻¹)]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s : ℝ => 1 / s ^ 2) (a := 0) (b := b - a) (c - b)
  rw [add_zero, hend] at hshift
  rw [hend] at hint
  simpa only [one_div] using hshift.symm.trans hint

/-- The integral of `s / (c - s) ^ 2` on an interval avoiding `c`. -/
theorem integral_div_sq_sub {a b c : ℝ} (h : c ∉ [[a, b]]) :
    (∫ s in a..b, s / (c - s) ^ 2) =
      Real.log ((c - b) / (c - a)) + c * ((c - b)⁻¹ - (c - a)⁻¹) := by
  have hne : ∀ s ∈ [[a, b]], c - s ≠ 0 := fun s hs h0 => h (sub_eq_zero.1 h0 ▸ hs)
  have hinv : IntervalIntegrable (fun s : ℝ => (c - s)⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun s => c - s) _).inv₀ hne)
  have hinv2 : IntervalIntegrable (fun s : ℝ => ((c - s) ^ 2)⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun s => (c - s) ^ 2) _).inv₀
      fun s hs => pow_ne_zero 2 (hne s hs))
  have hzero : (0 : ℝ) ∉ [[c - b, c - a]] := by
    rw [uIcc_comm, ← Set.image_const_sub_uIcc]
    rintro ⟨s, hs, hs0⟩
    exact hne s hs hs0
  calc (∫ s in a..b, s / (c - s) ^ 2)
      = ∫ s in a..b, (c * ((c - s) ^ 2)⁻¹ - (c - s)⁻¹) :=
        intervalIntegral.integral_congr fun s hs => by
          have := hne s hs
          field_simp
          ring
    _ = c * ((c - b)⁻¹ - (c - a)⁻¹) - Real.log ((c - a) / (c - b)) := by
        rw [intervalIntegral.integral_sub (hinv2.const_mul c) hinv,
          intervalIntegral.integral_const_mul, integral_inv_sq_sub h,
          intervalIntegral.integral_comp_sub_left (fun s : ℝ => s⁻¹), integral_inv hzero]
    _ = _ := by
        rw [← inv_div (c - b) (c - a), Real.log_inv]
        ring

/-- The integral of the squared reciprocal along a real segment that avoids zero. -/
theorem integral_inv_sq_lineMap {a b : ℝ} (h : (0 : ℝ) ∉ [[a, b]]) :
    (∫ t in (0 : ℝ)..1, (AffineMap.lineMap a b t ^ 2)⁻¹) = (a * b)⁻¹ := by
  by_cases hab : a = b
  · subst b
    simp [pow_two]
  have ha : a ≠ 0 := fun ha => h (ha ▸ left_mem_uIcc)
  have hb : b ≠ 0 := fun hb => h (hb ▸ right_mem_uIcc)
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hline (t : ℝ) : a + (b - a) * t = AffineMap.lineMap a b t := by
    rw [AffineMap.lineMap_apply_ring', add_comm, mul_comm]
  have hchange := intervalIntegral.mul_integral_comp_add_mul
    (f := fun x : ℝ => (x ^ 2)⁻¹) (a := 0) (b := 1) (b - a) a
  simp only [hline, mul_zero, add_zero, mul_one, add_sub_cancel] at hchange
  have hendpoint : (∫ s in a..b, (s ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
    simpa [neg_sq, sub_eq_add_neg, add_comm] using integral_inv_sq_sub (c := 0) h
  apply mul_left_cancel₀ hsub
  calc
    _ = a⁻¹ - b⁻¹ := hchange.trans hendpoint
    _ = _ := by field_simp

end EpsilonEridani
