/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import EpsilonEridani.Mathematics.SpecialFunctions.Gamma.Digamma.Extensions
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Taylor.Series

/-!
# The polygamma functions

The polygamma function of order `m` is the `m`-th derivative `ψ⁽ᵐ⁾` of the digamma function
`ψ = Γ'/Γ` (`Complex.digamma`), so `ψ⁽⁰⁾ = ψ`, `ψ⁽¹⁾` is the trigamma function, and so on. Mathlib
provides the digamma function but not its derivatives. This file defines them and proves the
facts that turn them into the meromorphic continuation of the harmonic sums
`∑_{i=1}^{N} 1/i^(m+1)` (`EpsilonEridani.Mathematics.HarmonicSum.SingleContinuation`):

* the recurrence `ψ⁽ᵐ⁾(s + 1) = ψ⁽ᵐ⁾(s) + (-1)ᵐ m! / s^(m+1)`, the `m`-th derivative of the
  recurrence `ψ(s + 1) = ψ(s) + 1/s`, and its iterate
  `ψ⁽ᵐ⁾(n + 1) = ψ⁽ᵐ⁾(1) + (-1)ᵐ m! ∑_{i=1}^{n} 1/i^(m+1)` at the natural numbers;
* the special values `ψ⁽ᵐ⁺¹⁾(1) = (-1)ᵐ (m + 1)! ζ(m + 2)`, read off from the Taylor series
  `ψ(1 + z) + γ = ∑_k (-1)ᵏ ζ(k + 2) z^(k+1)` of TauCeti; in particular `ψ'(1) = π²/6`;
* meromorphy, and analyticity away from the poles `0, -1, -2, …` of `ψ`.

## Main definitions

* `EpsilonEridani.polygamma m`: the polygamma function `ψ⁽ᵐ⁾ = iteratedDeriv m digamma`.

## Main statements

* `EpsilonEridani.polygamma_zero`, `EpsilonEridani.polygamma_succ`: `ψ⁽⁰⁾ = ψ` and
  `ψ⁽ᵐ⁺¹⁾ = (ψ⁽ᵐ⁾)'`, with `EpsilonEridani.deriv_polygamma` the simp direction and
  `EpsilonEridani.hasDerivAt_polygamma` the derivative away from the non-positive integers.
* `EpsilonEridani.meromorphic_polygamma`, `EpsilonEridani.analyticAt_polygamma`: `ψ⁽ᵐ⁾` is
  meromorphic on `ℂ` and analytic away from the non-positive integers.
* `EpsilonEridani.polygamma_apply_add_one`, `EpsilonEridani.polygamma_apply_add_nat`: the
  recurrence and its iterate.
* `EpsilonEridani.polygamma_succ_one`: `ψ⁽ᵐ⁺¹⁾(1) = (-1)ᵐ (m + 1)! ζ(m + 2)`, with
  `EpsilonEridani.polygamma_one_one`: `ψ'(1) = π²/6`.
* `EpsilonEridani.polygamma_nat_add_one`: the values at the positive integers.

## References

* NIST Digital Library of Mathematical Functions, §5.15, https://dlmf.nist.gov/5.15.
-/

public section

open Complex Filter Topology
open scoped Nat Real

namespace EpsilonEridani

/-- The polygamma function of order `m`, the `m`-th derivative `ψ⁽ᵐ⁾` of the digamma function
`ψ = Γ'/Γ`. It is meromorphic, with poles of order `m + 1` at `0, -1, -2, …`. -/
noncomputable def polygamma (m : ℕ) : ℂ → ℂ :=
  iteratedDeriv m digamma

theorem polygamma_def (m : ℕ) : polygamma m = iteratedDeriv m digamma :=
  (rfl)

/-- The polygamma function of order zero is the digamma function: `ψ⁽⁰⁾ = ψ`. -/
@[simp]
theorem polygamma_zero : polygamma 0 = digamma := by
  simp [polygamma_def]

/-- The polygamma function of order `m + 1` is the derivative of that of order `m`:
`ψ⁽ᵐ⁺¹⁾ = (ψ⁽ᵐ⁾)'`. -/
theorem polygamma_succ (m : ℕ) : polygamma (m + 1) = deriv (polygamma m) := by
  simp only [polygamma_def, iteratedDeriv_succ]

/-- `ψ⁽ᵐ⁾` is analytic away from its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem analyticAt_polygamma (m : ℕ) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    AnalyticAt ℂ (polygamma m) s := by
  rw [polygamma_def, iteratedDeriv_eq_iterate]
  exact (analyticAt_digamma hs).iterated_deriv m

/-- The derivative of `ψ⁽ᵐ⁾` is `ψ⁽ᵐ⁺¹⁾`. -/
@[simp]
theorem deriv_polygamma (m : ℕ) : deriv (polygamma m) = polygamma (m + 1) :=
  (polygamma_succ m).symm

/-- `ψ⁽ᵐ⁾` has derivative `ψ⁽ᵐ⁺¹⁾` away from its poles `0, -1, -2, …`. -/
theorem hasDerivAt_polygamma (m : ℕ) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    HasDerivAt (polygamma m) (polygamma (m + 1) s) s := by
  rw [polygamma_succ]
  exact (analyticAt_polygamma m hs).differentiableAt.hasDerivAt

/-- `ψ⁽ᵐ⁾` is differentiable away from its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem differentiableAt_polygamma (m : ℕ) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    DifferentiableAt ℂ (polygamma m) s :=
  (hasDerivAt_polygamma m hs).differentiableAt

/-- `ψ⁽ᵐ⁾` is continuous away from its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem continuousAt_polygamma (m : ℕ) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    ContinuousAt (polygamma m) s :=
  (analyticAt_polygamma m hs).continuousAt

/-- `ψ⁽ᵐ⁾` is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_polygamma (m : ℕ) : Meromorphic (polygamma m) := by
  simpa [polygamma_def, iteratedDeriv_eq_iterate] using meromorphic_digamma.iterated_deriv (n := m)

/-- **The recurrence** `ψ⁽ᵐ⁾(s + 1) = ψ⁽ᵐ⁾(s) + (-1)ᵐ m! / s^(m+1)`, away from the non-positive
integers. -/
theorem polygamma_apply_add_one (m : ℕ) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    polygamma m (s + 1) = polygamma m s + (-1) ^ m * m ! / s ^ (m + 1) := by
  -- differentiate `ψ(z + 1) = ψ(z) + z⁻¹`, which holds on a neighbourhood of `s`
  have heq : (fun z => digamma (z + 1)) =ᶠ[𝓝 s] digamma + Inv.inv := by
    filter_upwards [eventually_forall_ne_neg_natCast hs] with z hz
    exact digamma_apply_add_one z hz
  have hs0 : s ≠ 0 := by simpa using hs 0
  have h : iteratedDeriv m digamma (s + 1) =
      iteratedDeriv m digamma s + (-1) ^ m * m ! * s ^ (-1 - m : ℤ) := by
    have h := heq.iteratedDeriv_eq m
    rwa [iteratedDeriv_comp_add_const, iteratedDeriv_add (analyticAt_digamma hs).contDiffAt
      (contDiffAt_inv ℂ hs0), iteratedDeriv_eq_iterate (f := Inv.inv), iter_deriv_inv] at h
  rw [polygamma_def, h, zpow_sub₀ hs0, zpow_neg_one, zpow_natCast]
  field_simp
  ring

/-- **The iterated recurrence** `ψ⁽ᵐ⁾(s + n) = ψ⁽ᵐ⁾(s) + (-1)ᵐ m! ∑_{k<n} 1/(s + k)^(m+1)`, away
from the non-positive integers. -/
theorem polygamma_apply_add_nat (m : ℕ) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (n : ℕ) :
    polygamma m (s + n) =
      polygamma m s + (-1) ^ m * m ! * ∑ k ∈ Finset.range n, 1 / (s + k) ^ (m + 1) := by
  -- telescope `ψ⁽ᵐ⁾(s + n) - ψ⁽ᵐ⁾(s)` into the one-step increments given by the recurrence
  rw [Finset.eq_sum_range_sub (fun k : ℕ => polygamma m (s + k)) n, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k _ => ?_)
  have hsk : ∀ j : ℕ, s + k ≠ -j := fun j h => hs (k + j) (by push_cast; linear_combination h)
  rw [Nat.cast_succ, ← add_assoc, polygamma_apply_add_one m hsk]
  ring

/-- The Taylor coefficients of `ψ` at `1`: `ψ⁽ᵐ⁺¹⁾(1) / (m + 1)! = (-1)ᵐ ζ(m + 2)`. -/
private theorem polygamma_succ_one_div_factorial (m : ℕ) :
    polygamma (m + 1) 1 / ((m + 1)! : ℂ) = (-1) ^ m * riemannZeta (m + 2) := by
  -- the Taylor series of `ψ` at `1` supplied by TauCeti, as a formal power series
  let c : ℕ → ℂ
    | 0 => -Real.eulerMascheroniConstant
    | k + 1 => (-1) ^ k * riemannZeta (k + 2)
  have hq : HasFPowerSeriesAt digamma (FormalMultilinearSeries.ofScalars ℂ c) 1 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [mem_ball_zero_iff] at hz
    -- TauCeti's series, with its terms `c (k + 1) z^(k+1)` in the order of `hasFPowerSeriesAt_iff`
    have h : HasSum (fun k : ℕ => z ^ (k + 1) • c (k + 1))
        (digamma (1 + z) + Real.eulerMascheroniConstant) := by
      simpa only [c, smul_eq_mul, mul_comm (z ^ _)] using
        hasSum_digamma_one_add_add_eulerMascheroniConstant hz
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [FormalMultilinearSeries.coeff_ofScalars, c] using h
  have hp := (analyticAt_digamma (ne_neg_natCast_of_re_pos (by simp))).hasFPowerSeriesAt
    |>.eq_formalMultilinearSeries hq
  have := congrArg (fun p => FormalMultilinearSeries.coeff p (m + 1)) hp
  simpa [FormalMultilinearSeries.coeff_ofScalars, c, polygamma_def] using this

/-- **The values at `1`**: `ψ⁽ᵐ⁺¹⁾(1) = (-1)ᵐ (m + 1)! ζ(m + 2)`. -/
theorem polygamma_succ_one (m : ℕ) :
    polygamma (m + 1) 1 = (-1) ^ m * (m + 1)! * riemannZeta (m + 2) := by
  have h := polygamma_succ_one_div_factorial m
  rw [div_eq_iff (by exact_mod_cast (m + 1).factorial_ne_zero)] at h
  rw [h]
  ring

/-- The trigamma function at `1`: `ψ'(1) = ζ(2) = π²/6`. -/
theorem polygamma_one_one : polygamma 1 1 = π ^ 2 / 6 := by
  simpa [riemannZeta_two] using polygamma_succ_one 0

/-- The values at the positive integers:
`ψ⁽ᵐ⁾(n + 1) = ψ⁽ᵐ⁾(1) + (-1)ᵐ m! ∑_{i=1}^{n} 1/i^(m+1)`. -/
theorem polygamma_nat_add_one (m n : ℕ) :
    polygamma m (n + 1) =
      polygamma m 1 + (-1) ^ m * m ! * ∑ i ∈ Finset.range n, 1 / ((i + 1 : ℕ) : ℂ) ^ (m + 1) := by
  rw [add_comm (n : ℂ), polygamma_apply_add_nat m (ne_neg_natCast_of_re_pos (by simp)) n]
  simp_rw [Nat.cast_succ, add_comm (1 : ℂ)]

end EpsilonEridani
