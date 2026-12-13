/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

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

## Main statements

* `TauCeti.taylorSeries_deriv`: the Taylor series of `deriv f` is `d⁄dX` of the Taylor series of
  `f`.
* `TauCeti.order_taylorSeries_eq_zero_iff`: the Taylor series of `f` at `a` has order `0` exactly
  when `f a ≠ 0`.

## Implementation notes

The coefficient computation for the power series of `deriv f` adapts the proof of TauCeti's
`HasFPowerSeriesOnBall.deriv_ofScalars` (`TauCeti/Analysis/Analytic/OfScalars.lean`), generalised
from scalar power series to Taylor series with values in a normed commutative algebra.
-/

public section

open scoped PowerSeries

namespace TauCeti

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  [CompleteSpace A] {f : 𝕜 → A} {a : 𝕜}

omit [CompleteSpace A] in
/-- The power series of `deriv f` built from a power series `p` of `f`, namely `p.derivSeries`
evaluated at `1`, has `n`-th coefficient `(n + 1) • p.coeff (n + 1)`. Adapted from the proof of
TauCeti's `HasFPowerSeriesOnBall.deriv_ofScalars`. -/
private theorem coeff_apply_one_derivSeries (p : FormalMultilinearSeries 𝕜 𝕜 A) (n : ℕ) :
    ((ContinuousLinearMap.apply 𝕜 A (1 : 𝕜)).compFormalMultilinearSeries p.derivSeries).coeff n =
      (n + 1) • p.coeff (n + 1) := by
  -- Composing with evaluation at `1` turns the `n`-th coefficient, the value at `(1, …, 1)`,
  -- into the value of `p.derivSeries n (1, …, 1)` at `1`, which is `p.derivSeries.coeff n 1`.
  change p.derivSeries.coeff n 1 = _
  exact p.derivSeries_coeff_one n

/-- **Termwise differentiation of Taylor series.** For `f` analytic at `a` with values in a
complete normed commutative algebra, the Taylor series of `deriv f` at `a` is the formal
derivative of the Taylor series of `f` at `a`. -/
theorem taylorSeries_deriv (hf : AnalyticAt 𝕜 f a) :
    taylorSeries (deriv f) a = d⁄dX (taylorSeries f a) := by
  obtain ⟨p, r, hp⟩ := hf
  -- `deriv f` is `fderiv 𝕜 f` evaluated at `1`, whose power series is `p.derivSeries`.
  have hd : HasFPowerSeriesOnBall (deriv f)
      ((ContinuousLinearMap.apply 𝕜 A (1 : 𝕜)).compFormalMultilinearSeries p.derivSeries) a r :=
    (ContinuousLinearMap.apply 𝕜 A (1 : 𝕜)).comp_hasFPowerSeriesOnBall hp.fderiv
  ext n
  rw [PowerSeries.coeff_derivative, hd.hasFPowerSeriesAt.coeff_taylorSeries,
    hp.hasFPowerSeriesAt.coeff_taylorSeries, coeff_apply_one_derivSeries, nsmul_eq_mul, mul_comm,
    Nat.cast_succ]

omit [CompleteSpace A] in
/-- The Taylor series of `f` at `a` has order `0` exactly when `f a ≠ 0`: its constant
coefficient is `f a`. -/
theorem order_taylorSeries_eq_zero_iff : (taylorSeries f a).order = 0 ↔ f a ≠ 0 := by
  rw [← not_ne_iff, PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries,
    Function.iterate_zero_apply]

end TauCeti
