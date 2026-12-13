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
-/

public section

open scoped PowerSeries

namespace TauCeti

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  [CompleteSpace A] {f : 𝕜 → A} {a : 𝕜}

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
  have h1 := p.derivSeries_coeff_one n
  rw [nsmul_eq_mul, Nat.cast_succ] at h1
  rw [PowerSeries.coeff_derivative, hd.hasFPowerSeriesAt.coeff_taylorSeries,
    hp.hasFPowerSeriesAt.coeff_taylorSeries, mul_comm, ← h1, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff, ContinuousLinearMap.compFormalMultilinearSeries_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.apply_apply]

end TauCeti
