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
# The Taylor series of a derivative

For a function `f : 𝕜 → A` analytic at `a`, with values in a complete normed commutative
`𝕜`-algebra, the Taylor series of `deriv f` at `a` is the formal derivative of the Taylor series
of `f` at `a`: termwise differentiation of the expansion `∑ cₙ (z - a)ⁿ` gives the expansion of
the derivative, `∑ (n + 1) cₙ₊₁ (z - a)ⁿ`. This holds over any nontrivially normed field, of any
characteristic, since no factorial is divided by.

This is the coefficient identity from which differentiation of a meromorphic germ is compared with
the formal derivative of its Laurent series.

The file also records how the Taylor series behaves under a rescaling of the variable: the `n`-th
Taylor coefficient of `w ↦ f (c * w)` at `a` is `cⁿ` times that of `f` at `c * a`; multiplying
`f` by a constant `k` multiplies its Taylor series by `k`.

## Main statements

* `TauCeti.taylorSeries_deriv`: the Taylor series of `deriv f` is `d⁄dX` of the Taylor series of
  `f`.
* `TauCeti.order_taylorSeries_eq_zero_iff`: the Taylor series of `f` at `a` has order `0` exactly
  when `f a ≠ 0`.
* `TauCeti.dslope_smul_comp_mul_left`: one divided difference of `w ↦ k • f (c * w)` is `k * c`
  times a divided difference of `f`.
* `TauCeti.coeff_taylorSeries_comp_mul_left`: the Taylor coefficients of `w ↦ f (c * w)` are those
  of `f`, multiplied by powers of `c`.
* `TauCeti.taylorSeries_const_smul`: the Taylor series of `w ↦ k • f w` is `k` times that of `f`.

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

section NormedCommRing

variable [NormedCommRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

/-- **Termwise differentiation of Taylor series.** For `f` analytic at `a` with values in a
complete normed commutative algebra, the Taylor series of `deriv f` at `a` is the formal
derivative of the Taylor series of `f` at `a`. -/
@[simp]
theorem taylorSeries_deriv (hf : AnalyticAt 𝕜 f a) :
    taylorSeries (deriv f) a = d⁄dX (taylorSeries f a) := by
  obtain ⟨p, r, hp⟩ := hf
  -- `deriv f` is `fderiv 𝕜 f` evaluated at `1`, whose power series is `p.derivSeries`.
  have hd : HasFPowerSeriesOnBall (deriv f)
      ((ContinuousLinearMap.apply 𝕜 A (1 : 𝕜)).compFormalMultilinearSeries p.derivSeries) a r :=
    (ContinuousLinearMap.apply 𝕜 A (1 : 𝕜)).comp_hasFPowerSeriesOnBall hp.fderiv
  ext n
  -- The `n`-th coefficient of `hd`'s series is the value of `p.derivSeries n (1, …, 1)` at `1`,
  -- that is, `p.derivSeries.coeff n 1`, which Mathlib computes as `(n + 1) • p.coeff (n + 1)`.
  rw [PowerSeries.coeff_derivative, hd.hasFPowerSeriesAt.coeff_taylorSeries,
    hp.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff,
    ContinuousLinearMap.compFormalMultilinearSeries_apply', ContinuousLinearMap.apply_apply,
    ← FormalMultilinearSeries.coeff, p.derivSeries_coeff_one n]
  ring

end NormedCommRing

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
theorem taylorSeries_const_smul (k : 𝕜) (f : 𝕜 → A) (a : 𝕜) :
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
