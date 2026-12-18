/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficients of special products of power series

When `g` is divisible by `X ^ k`, its coefficients of `X⁰, …, X^{k-1}` vanish, so the Cauchy
product formula for the coefficient of `X ^ (n + k)` in `f * g` only involves the coefficients
of `g` from `X ^ k` on. Multiplication by the linear polynomial `a X + b` shifts and combines
coefficients: `[X^{n+1}] ((a X + b) f) = a [X^n] f + b [X^{n+1}] f`.

## Main statements

* `PowerSeries.coeff_mul_of_X_pow_dvd`:
  `[X^{n+k}] (f * g) = ∑_{i+j=n} [X^i] f [X^{j+k}] g` when `X ^ k ∣ g`.
* `PowerSeries.coeff_succ_X_mul_C_add_C_mul`, `PowerSeries.coeff_zero_X_mul_C_add_C_mul`: the
  coefficients of `(X * C a + C b) * f`; `PowerSeries.coeff_succ_X_mul_C_sub_C_mul` and
  `PowerSeries.coeff_zero_X_mul_C_sub_C_mul` for `(X * C a - C b) * f` over a ring.
-/

@[expose] public section

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- The coefficient of `X ^ (n + k)` in `f * g`, for `g` divisible by `X ^ k`, as a Cauchy
product `∑_{i+j=n} [X^i] f [X^{j+k}] g`: the coefficients of `X⁰, …, X^{k-1}` of `g` vanish. -/
theorem coeff_mul_of_X_pow_dvd {k : ℕ} {g : R⟦X⟧} (hg : X ^ k ∣ g) (f : R⟦X⟧) (n : ℕ) :
    coeff (n + k) (f * g) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff (p.2 + k) g := by
  obtain ⟨γ, rfl⟩ := hg
  rw [← mul_assoc, (commute_X_pow f k).eq, mul_assoc, coeff_X_pow_mul, coeff_mul]
  simp only [coeff_X_pow_mul]

/-- The coefficient of `X ^ (n + 1)` in `(a X + b) f` is `a [X^n] f + b [X^{n+1}] f`. -/
theorem coeff_succ_X_mul_C_add_C_mul (a b : R) (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((X * C a + C b) * f) = a * coeff n f + b * coeff (n + 1) f := by
  simp only [add_mul, map_add, mul_assoc, coeff_succ_X_mul, coeff_C_mul]

/-- The constant coefficient of `(a X + b) f` is `b [X⁰] f`. -/
theorem coeff_zero_X_mul_C_add_C_mul (a b : R) (f : R⟦X⟧) :
    coeff 0 ((X * C a + C b) * f) = b * coeff 0 f := by
  simp only [add_mul, map_add, mul_assoc, coeff_zero_X_mul, coeff_C_mul, zero_add]

section Ring

variable {R : Type*} [Ring R]

/-- The coefficient of `X ^ (n + 1)` in `(a X - b) f` is `a [X^n] f - b [X^{n+1}] f`. -/
theorem coeff_succ_X_mul_C_sub_C_mul (a b : R) (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((X * C a - C b) * f) = a * coeff n f - b * coeff (n + 1) f := by
  rw [sub_eq_add_neg, ← map_neg, coeff_succ_X_mul_C_add_C_mul, neg_mul, sub_eq_add_neg]

/-- The constant coefficient of `(a X - b) f` is `-(b [X⁰] f)`. -/
theorem coeff_zero_X_mul_C_sub_C_mul (a b : R) (f : R⟦X⟧) :
    coeff 0 ((X * C a - C b) * f) = -(b * coeff 0 f) := by
  rw [sub_eq_add_neg, ← map_neg, coeff_zero_X_mul_C_add_C_mul, neg_mul]

end Ring

end PowerSeries
