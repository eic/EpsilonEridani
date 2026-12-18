/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The Euler operator `X * d/dX` on formal power series

The operator `f ↦ X * f'` multiplies the coefficient of `X ^ n` by `n`
(`PowerSeries.coeff_X_pow_mul_iterate_derivative` in TauCeti, with `i = 1`). It therefore
preserves divisibility by every power of `X`, and over a semiring without additive torsion it
reflects it on series with vanishing constant term. These are the facts used to bound the order of
a power series from a differential equation it satisfies.

## Main statements

* `PowerSeries.derivative_X_mul`: the product rule `(X f)' = f + X f'`.
* `PowerSeries.X_pow_dvd_X_mul_derivative`: `X ^ k ∣ f` implies `X ^ k ∣ X * f'`.
* `PowerSeries.X_pow_dvd_X_mul_derivative_iff`: for `f` with zero constant term over a
  semiring without additive torsion, `X ^ k ∣ X * f'` if and only if `X ^ k ∣ f`.
-/

public section

namespace PowerSeries

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The product rule for multiplication by `X`: `(X f)' = f + X f'`. Not `@[simp]`: `simp` already
rewrites `d⁄dX (X * f)` to `X * d⁄dX f + f` by `Derivation.leibniz`. -/
theorem derivative_X_mul (f : R⟦X⟧) : d⁄dX (X * f) = f + X * d⁄dX f := by
  rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm]

/-- The Euler operator `X * d/dX` preserves divisibility by `X ^ k`. -/
theorem X_pow_dvd_X_mul_derivative {k : ℕ} {f : R⟦X⟧} (hf : X ^ k ∣ f) :
    X ^ k ∣ X * d⁄dX f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro m hm
  simpa [hf m hm] using coeff_X_pow_mul_iterate_derivative f 1 m

/-- Over a semiring without additive torsion, a power series with zero constant term is divisible
by `X ^ k` exactly when its image under the Euler operator `X * d/dX` is. -/
theorem X_pow_dvd_X_mul_derivative_iff [HasUniqueDiv R] {k : ℕ} {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : X ^ k ∣ X * d⁄dX f ↔ X ^ k ∣ f := by
  refine ⟨fun h => ?_, X_pow_dvd_X_mul_derivative⟩
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  cases m with
  | zero => rwa [coeff_zero_eq_constantCoeff_apply]
  | succ m =>
    -- `[X^{m+1}] (X f') = (m + 1) [X^{m+1}] f`, by TauCeti's coefficient formula with `i = 1`.
    have hm' : (m + 1) • coeff (m + 1) f = 0 := by
      simpa [nsmul_eq_mul, h (m + 1) hm] using
        (coeff_X_pow_mul_iterate_derivative f 1 (m + 1)).symm
    exact nsmul_right_injective m.succ_ne_zero (hm'.trans (nsmul_zero _).symm)

end CommSemiring

end PowerSeries
