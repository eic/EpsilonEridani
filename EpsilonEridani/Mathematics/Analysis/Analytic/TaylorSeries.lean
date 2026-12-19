/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Order and rescaling of Taylor series

Termwise differentiation of Taylor series, the coefficient identity from which differentiation of
a meromorphic germ is compared with the formal derivative of its Laurent series, is Tau Ceti's
`TauCeti.derivative_taylorSeries`. This file records when a Taylor series has order `0`, and how
it behaves under a rescaling of the variable: the `n`-th Taylor coefficient of `w ↦ f (c * w)` at
`a` is `cⁿ` times that of `f` at `c * a`; multiplying `f` by a constant `k` multiplies its Taylor
series by `k`.

## Main statements

* `TauCeti.order_taylorSeries_eq_zero_iff`: the Taylor series of `f` at `a` has order `0` exactly
  when `f a ≠ 0`.
* `TauCeti.dslope_smul_comp_mul_left`: one divided difference of `w ↦ k • f (c * w)` is `k * c`
  times a divided difference of `f`.
* `TauCeti.coeff_taylorSeries_comp_mul_left`: the Taylor coefficients of `w ↦ f (c * w)` are those
  of `f`, multiplied by powers of `c`.
* `TauCeti.taylorSeries_fun_const_smul`: the Taylor series of `w ↦ k • f w` is `k` times that of
  `f`.

## Implementation notes

The coefficient computation for the power series of `deriv f` adapts the proof of TauCeti's
`HasFPowerSeriesOnBall.deriv_ofScalars` (`TauCeti/Analysis/Analytic/OfScalars.lean`), generalised
from scalar power series to Taylor series with values in a normed commutative algebra.
-/

public section

open scoped PowerSeries

namespace TauCeti

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → A} {a : 𝕜}

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Divided differences of a rescaled function.** One divided difference of `w ↦ k • f (c * w)`
at `a` is `k * c` times the divided difference of `f` at `c * a`, evaluated at `c * w`. -/
theorem dslope_smul_comp_mul_left (f : 𝕜 → E) (k c a w : 𝕜) :
    dslope (fun w ↦ k • f (c * w)) a w = (k * c) • dslope f (c * a) (c * w) := by
  rcases eq_or_ne w a with rfl | hw
  · rw [dslope_same, dslope_same, deriv_fun_const_smul_field,
      deriv_comp_mul_left (f := f) (c := c) (x := w), mul_smul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [dslope_of_ne _ hw, slope_def_module]
  have hcw : c * w ≠ c * a := fun h ↦ hw (mul_left_cancel₀ hc h)
  rw [dslope_of_ne _ hw, dslope_of_ne _ hcw, slope_def_module, slope_def_module, ← smul_sub,
    smul_smul, smul_smul]
  congr 1
  field_simp

/-- The iterated divided differences of `w ↦ f (c * w)` at `a` are those of `f` at `c * a`,
evaluated at `c * w` and multiplied by powers of `c`. -/
theorem iterate_dslope_comp_mul_left (f : 𝕜 → E) (c a : 𝕜) (n : ℕ) :
    (Function.swap dslope a)^[n] (fun w ↦ f (c * w)) =
      fun w ↦ c ^ n • (Function.swap dslope (c * a))^[n] f (c * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext w
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.swap,
      dslope_smul_comp_mul_left, pow_succ]

end NormedSpace

variable [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The Taylor series of `f` at `a` has order `0` exactly when `f a ≠ 0`: its constant
coefficient is `f a`. -/
theorem order_taylorSeries_eq_zero_iff : (taylorSeries f a).order = 0 ↔ f a ≠ 0 := by
  rw [← not_ne_iff, PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries,
    Function.iterate_zero_apply]

/-- **Taylor coefficients of a rescaled function.** The `n`-th Taylor coefficient of
`w ↦ f (c * w)` at `a` is `cⁿ` times the `n`-th Taylor coefficient of `f` at `c * a`. -/
theorem coeff_taylorSeries_comp_mul_left (f : 𝕜 → A) (c a : 𝕜) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries (fun w ↦ f (c * w)) a) =
      c ^ n • PowerSeries.coeff n (taylorSeries f (c * a)) := by
  rw [coeff_taylorSeries, coeff_taylorSeries, iterate_dslope_comp_mul_left]

/-- **Taylor series of a constant multiple.** The Taylor series of `w ↦ k • f w` at `a` is `k`
times the Taylor series of `f` at `a`, for every function `f`. -/
@[simp]
theorem taylorSeries_fun_const_smul (k : 𝕜) (f : 𝕜 → A) (a : 𝕜) :
    taylorSeries (fun w ↦ k • f w) a = k • taylorSeries f a := by
  ext n
  rw [PowerSeries.coeff_smul]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    -- One divided difference of `k • f` is `k` times that of `f`.
    have hd : Function.swap dslope a (fun w ↦ k • f w) = fun w ↦ k • dslope f a w := by
      ext w
      simpa using dslope_smul_comp_mul_left f k 1 a w
    simpa only [coeff_taylorSeries, Function.iterate_succ_apply, hd] using ih (dslope f a)

end TauCeti
