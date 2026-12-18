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
* it satisfies the recurrence `S_a(s + 1) = S_a(s) + 1/(s + 1)^a`;
* it is meromorphic on `ℂ`, analytic away from the negative integers, and has a pole of order `a`
  with leading coefficient `-1` at each negative integer `-(m + 1)`.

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
  `EpsilonEridani.complexSingleHarmonicSum_add_nat`: the recurrence and its iterate.
* `EpsilonEridani.meromorphic_complexSingleHarmonicSum`,
  `EpsilonEridani.analyticAt_complexSingleHarmonicSum`: meromorphy and analyticity.
* `EpsilonEridani.meromorphicOrderAt_complexSingleHarmonicSum_neg_nat_succ` and
  `EpsilonEridani.meromorphicTrailingCoeffAt_complexSingleHarmonicSum_neg_nat_succ`: a pole of order
  `a` with leading coefficient `-1` at each negative integer, and
  `EpsilonEridani.tendsto_mul_complexSingleHarmonicSum_neg_nat_succ`: that coefficient as a limit.

## References

* J. Blümlein and S. Kurth, *Harmonic sums and Mellin transforms up to two-loop order*,
  Phys. Rev. D 60 (1999) 014018, arXiv:hep-ph/9810241.
-/

@[expose] public section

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

/-- The prefactor `(-1)^m / m!` of the continuation inverts the factor `(-1)^m m!` of the
polygamma recurrence. -/
private theorem neg_one_pow_mul_neg_one_pow (m : ℕ) : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
  rw [← mul_pow]
  simp

private theorem neg_one_pow_div_factorial_mul (m : ℕ) :
    (-1 : ℂ) ^ m / (m ! : ℂ) * ((-1) ^ m * m !) = 1 := by
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hm]
  linear_combination (m ! : ℂ) * neg_one_pow_mul_neg_one_pow m

/-- At weight one the continuation is the continuation `ψ(s + 1) + γ` of the first harmonic sum. -/
@[simp]
theorem complexSingleHarmonicSum_one : complexSingleHarmonicSum 1 = complexHarmonic := by
  funext s
  simp [complexSingleHarmonicSum_succ, complexHarmonic_apply, digamma_one]

/-- The continuation restricts to the single harmonic sums on the natural numbers. -/
@[simp]
theorem complexSingleHarmonicSum_natCast (a : ℕ) (n : ℕ) :
    complexSingleHarmonicSum a n = harmonicSum [(a : ℤ)] n := by
  obtain _ | m := a
  · simp [harmonicSum_eq_zero_of_zero_mem]
  rw [complexSingleHarmonicSum_succ, polygamma_natCast_add_one,
    add_sub_cancel_left, ← mul_assoc, neg_one_pow_div_factorial_mul, one_mul, harmonicSum_cons]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HarmonicSum.term_of_pos (by omega), show ((m : ℤ) + 1).natAbs = m + 1 by omega]
  push_cast
  simp

@[simp]
theorem complexSingleHarmonicSum_zero_right (a : ℕ) : complexSingleHarmonicSum a 0 = 0 := by
  obtain _ | m := a <;> simp [complexSingleHarmonicSum_succ]

/-- Away from the negative integers, `s + 1` avoids the poles `0, -1, -2, …` of `ψ⁽ᵐ⁾`. -/
private theorem add_one_ne_neg_natCast {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) (m : ℕ) :
    s + 1 ≠ -(m : ℂ) := fun h => hs m (by linear_combination h)

/-- **The iterated recurrence** `S_a(s + n) = S_a(s) + ∑_{k=1}^{n} 1/(s + k)^a`, away from the
negative integers. -/
theorem complexSingleHarmonicSum_add_nat {a : ℕ} (ha : a ≠ 0) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m + 1)) (n : ℕ) :
    complexSingleHarmonicSum a (s + n) =
      complexSingleHarmonicSum a s + ∑ k ∈ Finset.range n, 1 / (s + k + 1) ^ a := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [complexSingleHarmonicSum_succ, complexSingleHarmonicSum_succ,
    add_right_comm s (n : ℂ) 1, polygamma_apply_add_nat m (add_one_ne_neg_natCast hs)]
  have h := neg_one_pow_div_factorial_mul m
  simp_rw [add_right_comm s 1]
  linear_combination (∑ k ∈ Finset.range n, 1 / (s + k + 1) ^ (m + 1)) * h

/-- **The recurrence** `S_a(s + 1) = S_a(s) + 1/(s + 1)^a`, away from the negative integers. -/
theorem complexSingleHarmonicSum_add_one {a : ℕ} (ha : a ≠ 0) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    complexSingleHarmonicSum a (s + 1) = complexSingleHarmonicSum a s + 1 / (s + 1) ^ a := by
  simpa using complexSingleHarmonicSum_add_nat ha hs 1

/-- **The closed form** `S_a(s) = ζ(a) - (-1)^a / (a-1)! · ψ⁽ᵃ⁻¹⁾(s + 1)` for weight `a ≥ 2`. -/
theorem complexSingleHarmonicSum_eq_riemannZeta_sub {a : ℕ} (ha : 2 ≤ a) (s : ℂ) :
    complexSingleHarmonicSum a s =
      riemannZeta a - (-1) ^ a / ((a - 1)! : ℂ) * polygamma (a - 1) (s + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hm : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  rw [complexSingleHarmonicSum_succ, show m + 2 - 1 = m + 1 by omega, polygamma_succ_one]
  push_cast
  field_simp
  linear_combination (((m + 1)! : ℂ) * riemannZeta (m + 2)) * neg_one_pow_mul_neg_one_pow m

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
theorem analyticAt_complexSingleHarmonicSum (a : ℕ) {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    AnalyticAt ℂ (complexSingleHarmonicSum a) s := by
  obtain _ | m := a
  · exact analyticAt_const
  have h : AnalyticAt ℂ (fun s => polygamma m (s + 1)) s :=
    (analyticAt_polygamma _ (add_one_ne_neg_natCast hs)).comp_of_eq (f := fun z => z + 1)
      (by fun_prop) rfl
  exact analyticAt_const.mul (h.sub analyticAt_const)

/-- The regular part at the negative integer `-(m + 1)`: the function
`s ↦ S_a(s + m + 1) - ∑_{k<m} 1/(s + k + 1)^a`, which differs from `S_a` by the polar term
`1/(s + m + 1)^a` and is analytic at `-(m + 1)`. -/
private noncomputable def regularPart (a m : ℕ) (s : ℂ) : ℂ :=
  complexSingleHarmonicSum a (s + (m + 1 : ℕ)) - ∑ k ∈ Finset.range m, 1 / (s + k + 1) ^ a

private theorem analyticAt_regularPart (a m : ℕ) :
    AnalyticAt ℂ (regularPart a m) (-(m + 1 : ℂ)) := by
  refine AnalyticAt.sub ?_ (Finset.analyticAt_fun_sum _ fun k hk => ?_)
  · refine (analyticAt_complexSingleHarmonicSum a (s := 0) fun j => ?_).comp_of_eq
      (by fun_prop) (by push_cast; ring)
    rw [ne_eq, zero_eq_neg]
    exact_mod_cast Nat.succ_ne_zero j
  · refine analyticAt_const.div (by fun_prop) (pow_ne_zero _ ?_)
    rw [show -(m + 1 : ℂ) + k + 1 = k - m by ring, sub_ne_zero]
    exact_mod_cast (Finset.mem_range.1 hk).ne

/-- The Laurent presentation of the continuation at the negative integer `-(m + 1)`:
`S_a(s) = (s + m + 1)^(-a) g(s)` with `g` analytic and `g(-(m + 1)) = -1`. -/
private theorem complexSingleHarmonicSum_presentation {a : ℕ} (ha : a ≠ 0) (m : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-(m + 1 : ℂ)) ∧ g (-(m + 1 : ℂ)) = -1 ∧
      complexSingleHarmonicSum a =ᶠ[𝓝[≠] (-(m + 1 : ℂ))]
        fun s => (s - -(m + 1 : ℂ)) ^ (-(a : ℤ)) • g s := by
  refine ⟨fun s => (s + (m + 1)) ^ a * regularPart a m s - 1, ?_, by simp [ha], ?_⟩
  · exact (((analyticAt_id.add analyticAt_const).pow a).mul (analyticAt_regularPart a m)).sub
      analyticAt_const
  · filter_upwards [eventually_forall_ne_neg_nat_succ m, self_mem_nhdsWithin] with s hs hne
    have hne' : s + (m + 1) ≠ 0 := by
      rwa [← sub_neg_eq_add, sub_ne_zero]
    have hr : complexSingleHarmonicSum a s = regularPart a m s - 1 / (s + (m + 1)) ^ a := by
      rw [regularPart, complexSingleHarmonicSum_add_nat ha hs, Finset.sum_range_succ]
      ring
    rw [hr, sub_neg_eq_add, smul_eq_mul, zpow_neg, zpow_natCast]
    field_simp

/-- **The pole structure**: the continuation of `S_a` has a pole of order `a` at every negative
integer. -/
theorem meromorphicOrderAt_complexSingleHarmonicSum_neg_nat_succ {a : ℕ} (ha : a ≠ 0) (m : ℕ) :
    meromorphicOrderAt (complexSingleHarmonicSum a) (-(m + 1 : ℂ)) = -(a : ℤ) := by
  obtain ⟨g, hg, hg₁, h⟩ := complexSingleHarmonicSum_presentation ha m
  rw [show (-(a : ℤ) : WithTop ℤ) = ((-(a : ℤ) : ℤ) : WithTop ℤ) by norm_cast,
    meromorphicOrderAt_eq_int_iff (meromorphic_complexSingleHarmonicSum a _)]
  exact ⟨g, hg, by rw [hg₁]; norm_num, h⟩

/-- The leading coefficient of the continuation of `S_a` at every negative integer is `-1`:
`S_a(s) ~ -1/(s + m + 1)^a` as `s → -(m + 1)`. -/
theorem meromorphicTrailingCoeffAt_complexSingleHarmonicSum_neg_nat_succ {a : ℕ} (ha : a ≠ 0)
    (m : ℕ) : meromorphicTrailingCoeffAt (complexSingleHarmonicSum a) (-(m + 1 : ℂ)) = -1 := by
  obtain ⟨g, hg, hg₁, h⟩ := complexSingleHarmonicSum_presentation ha m
  exact (hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (by rw [hg₁]; norm_num) h).trans hg₁

/-- The leading coefficient as a limit: `(s + m + 1)^a S_a(s) → -1` as `s → -(m + 1)`. -/
theorem tendsto_mul_complexSingleHarmonicSum_neg_nat_succ {a : ℕ} (ha : a ≠ 0) (m : ℕ) :
    Tendsto (fun s => (s + (m + 1)) ^ a * complexSingleHarmonicSum a s) (𝓝[≠] (-(m + 1 : ℂ)))
      (𝓝 (-1)) := by
  obtain ⟨g, hg, hg₁, h⟩ := complexSingleHarmonicSum_presentation ha m
  rw [← hg₁]
  refine hg.continuousAt.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs hne
  have hne' : s + (m + 1) ≠ 0 := by
    rwa [← sub_neg_eq_add, sub_ne_zero]
  rw [hs, sub_neg_eq_add, smul_eq_mul, zpow_neg, zpow_natCast]
  field_simp

end EpsilonEridani
