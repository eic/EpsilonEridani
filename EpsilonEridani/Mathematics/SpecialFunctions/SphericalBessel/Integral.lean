/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial integrals of the spherical Bessel functions

The recurrence of the spherical Bessel functions makes
`r ^ (2 l + 3) j_{l + 1}(k r) / (k r) ^ (l + 1)` a primitive of
`r ^ (2 l + 2) j_l(k r) / (k r) ^ l`. For `l = 0` this gives the integral of `r² j_0(k r)` over
`[0, R]`, the radial form of the Fourier transform of a uniform ball of radius `R`.

## Main statements

* `hasDerivAt_pow_mul_sphericalBesselJDivPow`: the primitive.
* `integral_pow_mul_sphericalBesselJDivPow`: the integral over `[0, R]`.

## References

* NIST Digital Library of Mathematical Functions, §10.51(i),
  equation 10.51.3 with `m = 1`.
-/

public section

open MeasureTheory

namespace EpsilonEridani

/-- The primitive of `r ^ (2 l + 2) * sphericalBesselJDivPow l (k r)`, for every real `k`: it is
`r ^ (2 l + 3) * sphericalBesselJDivPow (l + 1) (k r)`. -/
theorem hasDerivAt_pow_mul_sphericalBesselJDivPow (l : ℕ) (k r : ℝ) :
    HasDerivAt (fun s => s ^ (2 * l + 3) * sphericalBesselJDivPow (l + 1) (k * s))
      (r ^ (2 * l + 2) * sphericalBesselJDivPow l (k * r)) r := by
  have hG := (hasDerivAt_sphericalBesselJDivPow (l + 1) (k * r)).comp r
    ((hasDerivAt_id' r).const_mul k)
  refine ((hasDerivAt_pow (2 * l + 3) r).mul hG).congr_deriv ?_
  have hrec := sq_mul_sphericalBesselJDivPow_add_two l (k * r)
  simp only [Function.comp_apply, Nat.add_succ_sub_one]
  push_cast
  linear_combination -r ^ (2 * l + 2) * hrec

/-- The radial integral `∫₀ᴿ r ^ (2 l + 2) j_l(k r) / (k r) ^ l dr =
R ^ (2 l + 3) j_{l + 1}(k R) / (k R) ^ (l + 1)`, written with the functions
`sphericalBesselJDivPow`, so that `k = 0` is included. -/
theorem integral_pow_mul_sphericalBesselJDivPow (l : ℕ) (k R : ℝ) :
    ∫ r in (0 : ℝ)..R, r ^ (2 * l + 2) * sphericalBesselJDivPow l (k * r) =
      R ^ (2 * l + 3) * sphericalBesselJDivPow (l + 1) (k * R) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_pow_mul_sphericalBesselJDivPow l k r)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

end EpsilonEridani
