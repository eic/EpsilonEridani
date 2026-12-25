/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre

/-!
# Legendre polynomials as zonal polynomials

The three-dimensional zonal polynomials of TauCeti agree with the Legendre polynomials
defined by Bonnet's recurrence. The identification uses TauCeti's `zonalPolynomial_three`
and `EpsilonEridani.Polynomial.shiftedLegendre_map_eq_legendre_comp`.
-/

public section

namespace EpsilonEridani

open TauCeti EpsilonEridani.Polynomial
open _root_.Polynomial (C X comp_assoc comp_X)

/-- The normalized three-dimensional zonal polynomial is the Legendre polynomial. -/
theorem zonalPolynomial_three_eq_legendre (l : ℕ) : zonalPolynomial 3 l = legendre l := by
  rw [zonalPolynomial_three, _root_.Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp,
    shiftedLegendre_map_eq_legendre_comp, comp_assoc]
  have htwo : 2 * C (1 / 2 : ℝ) = 1 := by
    rw [← _root_.Polynomial.C_ofNat, ← _root_.Polynomial.C_mul]
    norm_num
  have harg : (1 - 2 * X : _root_.Polynomial ℝ).comp (C (1 / 2) * (1 - X)) = X := by
    simp only [_root_.Polynomial.sub_comp, _root_.Polynomial.one_comp,
      _root_.Polynomial.mul_comp, _root_.Polynomial.ofNat_comp, _root_.Polynomial.X_comp,
      Nat.cast_ofNat]
    rw [← mul_assoc, htwo, one_mul, sub_sub_cancel]
  rw [harg, comp_X]

end EpsilonEridani
