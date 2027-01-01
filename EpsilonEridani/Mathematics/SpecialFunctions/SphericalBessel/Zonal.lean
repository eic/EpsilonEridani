/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument

/-!
# The zonal Bessel function in two and three dimensions

TauCeti's zonal Bessel function `Ω_n(λ, r)` is the mean of a plane wave of frequency `λ` over the
sphere of radius `r` in `n` dimensions. For `n = 3` it is elementary: it is the spherical Bessel
function of order zero, `Ω₃(λ, r) = j_0(λ r) = sin (λ r) / (λ r)`. For `n = 2` it is the Bessel
function `Ω₂(λ, r) = J₀(λ r)`.

## Main statements

* `besselZonal_two`: `Ω₂(λ, r) = J₀(λ r)` for a complex frequency `λ`.
* `besselZonal_three_of_ne_zero`: `Ω₃(λ, r) = sin (λ r) / (λ r)` for a complex frequency `λ` with
  `λ r ≠ 0`.
* `besselZonal_three`: `Ω₃(λ, r) = sinc (λ r)` for a real frequency `λ`, and
  `besselZonal_three_two_pi`: its case `λ = 2π`, the frequency of Mathlib's Fourier transform.
-/

public section

open Real TauCeti

namespace EpsilonEridani

/-- The zonal Bessel function of the plane is the Bessel function of order zero,
`Ω₂(λ, r) = J₀(λ r)`. -/
@[simp]
theorem besselZonal_two (lam : ℂ) (r : ℝ) :
    besselZonal 2 lam r = Complex.besselJ 0 (lam * r) := by
  simpa using cpow_mul_besselZonal_eq_gamma_mul_besselJ 2 lam r

/-- The zonal Bessel function of three-dimensional space at a complex frequency:
`Ω₃(λ, r) = sin (λ r) / (λ r)`, where `λ r ≠ 0`. At `λ r = 0` its value is `1`. -/
theorem besselZonal_three_of_ne_zero {lam : ℂ} {r : ℝ} (h : lam * r ≠ 0) :
    besselZonal 3 lam r = Complex.sin (lam * r) / (lam * r) := by
  have hΓ : Complex.Gamma (3 / 2) = 1 / 2 * Complex.Gamma (1 / 2) := by
    rw [← Complex.Gamma_add_one _ (by norm_num)]
    norm_num
  have hs := Complex.Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four
    (lam * r * Complex.I)
  rw [Complex.sinh_mul_I] at hs
  rw [besselZonal_eq_gamma_mul_regularizedHGFun_mul_I, Nat.cast_ofNat, hΓ, eq_div_iff h]
  refine mul_right_cancel₀ Complex.I_ne_zero ?_
  linear_combination hs

/-- The zonal Bessel function of three-dimensional space at a real frequency is the cardinal sine:
`Ω₃(λ, r) = sinc (λ r)`, with the value `1` at `λ r = 0` included. -/
@[simp]
theorem besselZonal_three (lam r : ℝ) : besselZonal 3 lam r = sinc (lam * r) := by
  rcases eq_or_ne (lam * r) 0 with h | h
  · rcases mul_eq_zero.1 h with rfl | rfl <;> simp
  · rw [besselZonal_three_of_ne_zero (by exact_mod_cast h), sinc_of_ne_zero h]
    simp

/-- `Ω₃(2π, r) = sinc (2π r)`. The frequency `2π` of the Fourier transform is written `2 * (π : ℂ)`,
the form that `simp` reaches, which is not syntactically the cast of a real number. -/
@[simp]
theorem besselZonal_three_two_pi (r : ℝ) : besselZonal 3 (2 * π) r = sinc (2 * π * r) := by
  simpa using besselZonal_three (2 * π) r

end EpsilonEridani
