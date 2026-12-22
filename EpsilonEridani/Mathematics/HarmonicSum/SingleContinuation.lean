/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HarmonicSum.Basic
public import EpsilonEridani.Mathematics.HarmonicSum.Continuation
public import EpsilonEridani.Mathematics.SpecialFunctions.Gamma.Polygamma
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Algebra.Ring.Parity

/-!
# The meromorphic continuation of the single harmonic sums

The single harmonic sum of weight `a ≥ 1` is `S_a(N) = ∑_{i=1}^{N} 1/i^a`, the nested harmonic sum
`harmonicSum [a] N` of a one-element multi-index. Through the polygamma function
`ψ⁽ᵃ⁻¹⁾` (`EpsilonEridani.polygamma`) it continues to the meromorphic function

  `S_a(s) = (-1)^(a-1) / (a-1)! · (ψ⁽ᵃ⁻¹⁾(s + 1) - ψ⁽ᵃ⁻¹⁾(1))`,

which for `a = 1` is the continuation `ψ(s + 1) + γ` of the first harmonic sum
(`EpsilonEridani.complexHarmonic`), and for `a ≥ 2` is the closed form

  `S_a(s) = ζ(a) - (-1)^a / (a-1)! · ψ⁽ᵃ⁻¹⁾(s + 1)`,

in particular `S₂(s) = π²/6 - ψ'(s + 1)` at weight two. This file defines that continuation,
`complexSingleHarmonicSum`, and develops its basic theory:

* it restricts to `harmonicSum [a]` on the natural numbers, including at the degenerate index
  `a = 0`, where both vanish;
* for `a ≥ 1`, it satisfies the recurrence `S_a(s + 1) = S_a(s) + 1/(s + 1)^a`;
* it is meromorphic on `ℂ` and analytic away from the negative integers, and for `a ≥ 1` it has a
  pole of order `a` with leading coefficient `-1` at each negative integer `-(m + 1)`.

The moments of the splitting kernels beyond leading order are rational functions of the moment
variable `N` and harmonic sums of `N` of weight two and higher; the continuation is what makes them
functions of a complex moment variable, as the inversion contour of the Mellin transform needs.

## Main definitions

* `EpsilonEridani.complexSingleHarmonicSum a`: the continuation of `S_a`.

## Main statements

* `EpsilonEridani.complexSingleHarmonicSum_natCast`: `S_a(n) = harmonicSum [a] n`.
* `EpsilonEridani.complexSingleHarmonicSum_one`: at weight one the continuation is
  `complexHarmonic`.
* `EpsilonEridani.complexSingleHarmonicSum_eq_riemannZeta_sub`: the closed form through `ζ(a)` for
  `a ≥ 2`, and `EpsilonEridani.complexSingleHarmonicSum_two` at weight two.
* `EpsilonEridani.complexSingleHarmonicSum_add_one`,
  `EpsilonEridani.complexSingleHarmonicSum_add_nat`: the recurrence and its iterate, for `a ≥ 1`.
* `EpsilonEridani.meromorphic_complexSingleHarmonicSum`,
  `EpsilonEridani.analyticAt_complexSingleHarmonicSum`: meromorphy and analyticity, with
  `EpsilonEridani.continuousAt_complexSingleHarmonicSum` and
  `EpsilonEridani.analyticAt_complexSingleHarmonicSum_of_ne_neg_natCast`.
* `EpsilonEridani.meromorphicOrderAt_complexSingleHarmonicSum_neg_nat_succ` and
  `EpsilonEridani.meromorphicTrailingCoeffAt_complexSingleHarmonicSum_neg_nat_succ`: for `a ≥ 1`, a
  pole of order `a` with leading coefficient `-1` at each negative integer, and
  `EpsilonEridani.tendsto_pow_mul_complexSingleHarmonicSum_neg_nat_succ`: that coefficient as a
  limit.

## References

* J. Blümlein and S. Kurth, *Harmonic sums and Mellin transforms up to two-loop order*,
  Phys. Rev. D 60 (1999) 014018, arXiv:hep-ph/9810241.
-/

public section

open Complex Filter Topology
open scoped Nat Real

namespace EpsilonEridani

/-- The meromorphic continuation of the single harmonic sum `S_a(N) = ∑_{i=1}^{N} 1/i^a` to complex
argument via the polygamma function, `S_a(s) = (-1)^(a-1) / (a-1)! · (ψ⁽ᵃ⁻¹⁾(s + 1) - ψ⁽ᵃ⁻¹⁾(1))`
for `a ≥ 1`. At the degenerate index `a = 0` it is the zero function, matching
`harmonicSum [0] = 0` (the summand `HarmonicSum.term 0` vanishes). It agrees with `harmonicSum [a]`
on `ℕ` (`complexSingleHarmonicSum_natCast`) and, for `a ≥ 1`, inherits the recurrence of `ψ⁽ᵃ⁻¹⁾`
(`complexSingleHarmonicSum_add_one`); at `a = 1` it is `complexHarmonic`
(`complexSingleHarmonicSum_one`).

As for `complexHarmonic`, this is the standard continuation used in the literature: the values on
`ℕ` alone do not determine an analytic extension. -/
noncomputable def complexSingleHarmonicSum : ℕ → ℂ → ℂ
  | 0, _ => 0
  | m + 1, s => (-1) ^ m / (m ! : ℂ) * (polygamma m (s + 1) - polygamma m 1)

/-- At the degenerate index `0` the continuation is zero, as `harmonicSum [0]` is. -/
@[simp]
theorem complexSingleHarmonicSum_zero_left : complexSingleHarmonicSum 0 = 0 :=
  (rfl)

/-- The closed form at a positive index `m + 1`, through `ψ⁽ᵐ⁾`. -/
theorem complexSingleHarmonicSum_succ (m : ℕ) (s : ℂ) :
    complexSingleHarmonicSum (m + 1) s =
      (-1) ^ m / (m ! : ℂ) * (polygamma m (s + 1) - polygamma m 1) :=
  (rfl)

/-- At weight one the continuation is the continuation `ψ(s + 1) + γ` of the first harmonic sum. -/
@[simp]
theorem complexSingleHarmonicSum_one : complexSingleHarmonicSum 1 = complexHarmonic := by
  funext s
  simp [complexSingleHarmonicSum_succ, complexHarmonic_apply, digamma_one]

/-- The prefactor `(-1)ᵐ / m!` of `S_{m+1}` cancels the factor `(-1)ᵐ m!` of the polygamma
recurrence. -/
private theorem neg_one_pow_div_factorial_mul (m : ℕ) :
    (-1 : ℂ) ^ m / m ! * ((-1) ^ m * m !) = 1 := by
  rw [div_mul_eq_mul_div, TauCeti.neg_one_pow_mul_neg_one_pow_mul,
    div_self (Nat.cast_ne_zero.2 m.factorial_ne_zero)]

/-- The continuation restricts to the single harmonic sums on the natural numbers. -/
@[simp]
theorem complexSingleHarmonicSum_natCast (a : ℕ) (n : ℕ) :
    complexSingleHarmonicSum a n = harmonicSum [(a : ℤ)] n := by
  obtain _ | m := a
  · simp [harmonicSum_eq_zero_of_zero_mem]
  rw [complexSingleHarmonicSum_succ, polygamma_nat_add_one, add_sub_cancel_left, ← mul_assoc,
    neg_one_pow_div_factorial_mul, one_mul, harmonicSum_cons]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HarmonicSum.term_of_pos (by omega)]
  simp [Int.natAbs_add_of_nonneg]

@[simp]
theorem complexSingleHarmonicSum_zero_right (a : ℕ) : complexSingleHarmonicSum a 0 = 0 := by
  simpa using complexSingleHarmonicSum_natCast a 0

/-- The continuation restricts to the single harmonic sums on the natural number literals. -/
@[simp]
theorem complexSingleHarmonicSum_ofNat (a n : ℕ) [n.AtLeastTwo] :
    complexSingleHarmonicSum a (ofNat(n)) = harmonicSum [(a : ℤ)] (ofNat(n)) :=
  complexSingleHarmonicSum_natCast a n

/-- **The recurrence** `S_a(s + 1) = S_a(s) + 1/(s + 1)^a` for `a ≥ 1`, away from the negative
integers. -/
theorem complexSingleHarmonicSum_add_one {a : ℕ} (ha : a ≠ 0) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    complexSingleHarmonicSum a (s + 1) = complexSingleHarmonicSum a s + 1 / (s + 1) ^ a := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [complexSingleHarmonicSum_succ, complexSingleHarmonicSum_succ,
    polygamma_apply_add_one m (add_one_ne_neg_natCast hs)]
  linear_combination (1 / (s + 1) ^ (m + 1)) * neg_one_pow_div_factorial_mul m

/-- **The iterated recurrence** `S_a(s + n) = S_a(s) + ∑_{k=1}^{n} 1/(s + k)^a` for `a ≥ 1`, away
from the negative integers. -/
theorem complexSingleHarmonicSum_add_nat {a : ℕ} (ha : a ≠ 0) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m + 1)) (n : ℕ) :
    complexSingleHarmonicSum a (s + n) =
      complexSingleHarmonicSum a s + ∑ k ∈ Finset.range n, 1 / (s + k + 1) ^ a :=
  add_nat_eq_add_sum_of_add_one (fun _ => complexSingleHarmonicSum_add_one ha) hs n

/-- **The closed form** `S_a(s) = ζ(a) - (-1)^a / (a-1)! · ψ⁽ᵃ⁻¹⁾(s + 1)` for weight `a ≥ 2`. -/
theorem complexSingleHarmonicSum_eq_riemannZeta_sub {a : ℕ} (ha : 2 ≤ a) (s : ℂ) :
    complexSingleHarmonicSum a s =
      riemannZeta a - (-1) ^ a / ((a - 1)! : ℂ) * polygamma (a - 1) (s + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [complexSingleHarmonicSum_succ, Nat.add_succ_sub_one, polygamma_succ_one]
  push_cast
  -- by `ψ⁽ᵐ⁺¹⁾(1) = (-1)ᵐ (m + 1)! ζ(m + 2)`, the `ζ` term has the coefficient
  -- `(-1)ᵐ⁺¹ (-1)ᵐ (m + 1)!/(m + 1)!`, which is `-1` by the sign identity `hsign` and the
  -- cancellation `hdiv`; the `ψ⁽ᵐ⁺¹⁾(s + 1)` terms agree by `ring`
  have hsign : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
    rw [← pow_add, (Even.add_self m).neg_one_pow]
  have hdiv : ((m + 1)! : ℂ) / (m + 1)! = 1 :=
    div_self (by exact_mod_cast (m + 1).factorial_ne_zero)
  linear_combination riemannZeta (m + 2) * hsign +
    riemannZeta (m + 2) * (-1) ^ m * (-1) ^ m * hdiv

/-- **Weight two**: `S₂(s) = π²/6 - ψ'(s + 1)`. -/
theorem complexSingleHarmonicSum_two (s : ℂ) :
    complexSingleHarmonicSum 2 s = π ^ 2 / 6 - polygamma 1 (s + 1) := by
  simp [complexSingleHarmonicSum_eq_riemannZeta_sub le_rfl, riemannZeta_two]

/-- The continuation is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_complexSingleHarmonicSum (a : ℕ) :
    Meromorphic (complexSingleHarmonicSum a) := by
  obtain _ | m := a
  · exact fun s => MeromorphicAt.const 0 s
  have h : Meromorphic fun s => polygamma m (s + 1) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.2 (meromorphic_polygamma _)
  exact fun s => (MeromorphicAt.const _ s).mul ((h s).sub (MeromorphicAt.const _ s))

/-- The continuation is analytic away from the negative integers. -/
@[fun_prop]
theorem analyticAt_complexSingleHarmonicSum {a : ℕ} {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    AnalyticAt ℂ (complexSingleHarmonicSum a) s := by
  obtain _ | m := a
  · exact analyticAt_const
  have h : AnalyticAt ℂ (fun s => polygamma m (s + 1)) s :=
    (analyticAt_polygamma _ (add_one_ne_neg_natCast hs)).comp_of_eq (f := fun z => z + 1)
      (by fun_prop) rfl
  exact analyticAt_const.mul (h.sub analyticAt_const)

/-- The continuation is continuous away from the negative integers. -/
@[fun_prop]
theorem continuousAt_complexSingleHarmonicSum {a : ℕ} {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    ContinuousAt (complexSingleHarmonicSum a) s :=
  (analyticAt_complexSingleHarmonicSum hs).continuousAt

/-- The continuation is analytic away from the non-positive integers:
`analyticAt_complexSingleHarmonicSum` under the hypothesis `∀ m : ℕ, s ≠ -m` that the rational
factors next to `S_a(s)` need. -/
@[fun_prop]
theorem analyticAt_complexSingleHarmonicSum_of_ne_neg_natCast {a : ℕ} {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -m) : AnalyticAt ℂ (complexSingleHarmonicSum a) s :=
  analyticAt_complexSingleHarmonicSum fun m h => hs (m + 1) (by push_cast; exact h)

/-- The continuation is analytic at `0`, the base point of its pole argument. -/
private theorem analyticAt_complexSingleHarmonicSum_zero (a : ℕ) :
    AnalyticAt ℂ (complexSingleHarmonicSum a) 0 :=
  analyticAt_complexSingleHarmonicSum zero_ne_neg_natCast_add_one

/-- **The pole structure**: for `a ≥ 1`, the continuation of `S_a` has a pole of order `a` at every
negative integer. -/
theorem meromorphicOrderAt_complexSingleHarmonicSum_neg_nat_succ {a : ℕ} (ha : a ≠ 0) (m : ℕ) :
    meromorphicOrderAt (complexSingleHarmonicSum a) (-(m + 1 : ℂ)) = -(a : ℤ) :=
  meromorphicOrderAt_neg_nat_succ_of_add_one ha (analyticAt_complexSingleHarmonicSum_zero a)
    (fun _ => complexSingleHarmonicSum_add_one ha) m

/-- For `a ≥ 1`, the leading coefficient of the continuation of `S_a` at every negative integer is
`-1`: `S_a(s) ~ -1/(s + m + 1)^a` as `s → -(m + 1)`. -/
theorem meromorphicTrailingCoeffAt_complexSingleHarmonicSum_neg_nat_succ {a : ℕ} (ha : a ≠ 0)
    (m : ℕ) : meromorphicTrailingCoeffAt (complexSingleHarmonicSum a) (-(m + 1 : ℂ)) = -1 :=
  meromorphicTrailingCoeffAt_neg_nat_succ_of_add_one ha (analyticAt_complexSingleHarmonicSum_zero a)
    (fun _ => complexSingleHarmonicSum_add_one ha) m

/-- The leading coefficient as a limit: for `a ≥ 1`, `(s + m + 1)^a S_a(s) → -1` as
`s → -(m + 1)`. -/
theorem tendsto_pow_mul_complexSingleHarmonicSum_neg_nat_succ {a : ℕ} (ha : a ≠ 0) (m : ℕ) :
    Tendsto (fun s => (s + (m + 1)) ^ a * complexSingleHarmonicSum a s) (𝓝[≠] (-(m + 1 : ℂ)))
      (𝓝 (-1)) :=
  tendsto_pow_mul_neg_nat_succ_of_add_one ha (analyticAt_complexSingleHarmonicSum_zero a)
    (fun _ => complexSingleHarmonicSum_add_one ha) m

end EpsilonEridani
