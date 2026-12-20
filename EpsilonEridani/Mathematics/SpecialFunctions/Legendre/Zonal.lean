/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# Legendre polynomials as zonal polynomials

The three-dimensional zonal polynomials of TauCeti agree with the Legendre polynomials
defined by Bonnet's recurrence. The identification uses TauCeti's `zonalPolynomial_three`
and the recurrence `legP_succ_succ` for Mathlib's shifted Legendre polynomials.
-/

public section

namespace EpsilonEridani

open TauCeti EpsilonEridani.Polynomial

/-- The normalized three-dimensional zonal polynomial is the Legendre polynomial. -/
theorem zonalPolynomial_three_eq_legendre (l : ℕ) : zonalPolynomial 3 l = legendre l := by
  rw [zonalPolynomial_three, _root_.Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp]
  apply _root_.Polynomial.funext
  intro x
  simp only [_root_.Polynomial.eval_comp, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_sub, _root_.Polynomial.eval_one, _root_.Polynomial.eval_X]
  have harg : (1 / 2 : ℝ) * (1 - x) = (1 - x) / 2 := by ring
  rw [harg]
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [legendre_one, _root_.Polynomial.eval_X] using
      _root_.Polynomial.legP_one x
  | more n h₀ h₁ =>
    have hz := legP_succ_succ n x
    have hl := add_two_mul_legendre_add_two_eval n x
    rw [← h₀, ← h₁] at hl
    exact mul_left_cancel₀ (by positivity : (n + 2 : ℝ) ≠ 0) (hz.trans hl.symm)

end EpsilonEridani
