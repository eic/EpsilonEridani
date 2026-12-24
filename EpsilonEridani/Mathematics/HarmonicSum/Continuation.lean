/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import EpsilonEridani.Mathematics.SpecialFunctions.Gamma.Digamma.Extensions
import EpsilonEridani.Mathematics.Analysis.Normed.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# The meromorphic continuation of the first harmonic sum

The first harmonic sum `S₁(N) = ∑_{i=1}^{N} 1/i` (Mathlib's `harmonic`) is defined for natural `N`
only. Through the digamma function `ψ = Γ'/Γ` (`Complex.digamma`) it continues to the meromorphic
function

  `S₁(s) = ψ(s + 1) + γ`,

with `γ` the Euler–Mascheroni constant. This file defines that continuation, `complexHarmonic`,
and develops its basic theory:

* it restricts to `harmonic` on the natural numbers;
* it satisfies the recurrence `S₁(s + 1) = S₁(s) + 1/(s + 1)` and the reflection formula
  `S₁(-s) = S₁(s - 1) + π cot(π s)`;
* it is meromorphic on `ℂ`, analytic away from the negative integers, and has a simple pole with
  residue `-1` at each negative integer `-(m + 1)`;
* it is Lipschitz on every closed right half-plane `a ≤ Re s` with `a > 0`.

The analyticity of `Γ` and `ψ` away from the non-positive integers, which these regularity
statements rest on, is proved in
`EpsilonEridani.Mathematics.SpecialFunctions.Gamma.Digamma.Extensions`.

The continuation matters because the Mellin moments of the splitting kernels are rational
functions of the moment variable `N` and harmonic sums of `N`; the inversion contour of the
Mellin transform runs through complex `N`, and the pole structure of the moments in the complex
plane is what controls the behaviour of the densities in momentum-fraction space.

## Main definitions

* `EpsilonEridani.complexHarmonic`: the continuation `s ↦ ψ(s + 1) + γ` of `S₁`.

## Main statements

* `EpsilonEridani.complexHarmonic_natCast`: `complexHarmonic n = harmonic n`, with
  `complexHarmonic_zero`, `complexHarmonic_one` and `complexHarmonic_ofNat` evaluating the
  continuation at the natural number literals.
* `EpsilonEridani.complexHarmonic_add_one`: the recurrence `S₁(s + 1) = S₁(s) + 1/(s + 1)`.
* `EpsilonEridani.complexHarmonic_neg`: the reflection formula.
* `EpsilonEridani.norm_complexHarmonic_sub_le`, `EpsilonEridani.lipschitzOnWith_complexHarmonic`:
  on the closed half-plane `a ≤ Re s`, `a > 0`, the continuation is Lipschitz with constant `1/a`.
* `EpsilonEridani.analyticAt_complexHarmonic`: analyticity away from the negative integers, with
  `analyticAt_complexHarmonic_of_ne_neg_natCast` for the hypothesis form excluding all
  non-positive integers and `analyticAt_complexHarmonic_one` at `s = 1`.
* `EpsilonEridani.meromorphicTrailingCoeffAt_complexHarmonic_neg_nat_succ`:
  the trailing coefficient at each negative integer is `-1`.
* `EpsilonEridani.meromorphicOrderAt_complexHarmonic_neg_nat_succ` and
  `EpsilonEridani.tendsto_mul_complexHarmonic_neg_nat_succ`: a simple pole with residue `-1`
  at each negative integer.
* `EpsilonEridani.add_nat_eq_add_sum_of_add_one`: the iterate
  `f(s + n) = f(s) + ∑_{k<n} 1/(s + k + 1)^a` of a recurrence `f(s + 1) = f(s) + 1/(s + 1)^a`.
* `EpsilonEridani.exists_presentation_neg_nat_succ_of_add_one`,
  `EpsilonEridani.meromorphicOrderAt_neg_nat_succ_of_add_one`,
  `EpsilonEridani.meromorphicTrailingCoeffAt_neg_nat_succ_of_add_one` and
  `EpsilonEridani.tendsto_pow_mul_neg_nat_succ_of_add_one`: the shared pole argument — for
  `a ≠ 0`, a function analytic at `0` obeying `f(s + 1) = f(s) + 1/(s + 1)^a` away from the
  negative integers has a pole of order `a` with leading coefficient `-1` at each negative
  integer. The pole statements for `complexHarmonic` (`a = 1`) and for the higher single harmonic
  sums are derived from it.

## References

* J. Blümlein and S. Kurth, *Harmonic sums and Mellin transforms up to two-loop order*,
  Phys. Rev. D 60 (1999) 014018, arXiv:hep-ph/9810241.
* J. Blümlein, *Analytic continuation of Mellin transforms up to two-loop order*,
  Comput. Phys. Commun. 133 (2000) 76, arXiv:hep-ph/0003100.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace EpsilonEridani

/-- The meromorphic continuation of the first harmonic sum `S₁(N) = harmonic N` to complex
argument via the digamma function, `S₁(s) = ψ(s + 1) + γ`, with `γ` the Euler–Mascheroni
constant. It is meromorphic, with simple poles at the negative integers.

This is the standard continuation used in the literature, not the unique one: the naturals have
no accumulation point in `ℂ`, so the values `harmonic n` alone do not determine an analytic
extension. It agrees with `harmonic` on `ℕ` (`complexHarmonic_natCast`) and inherits the
recurrence of `ψ` (`complexHarmonic_add_one`). -/
noncomputable def complexHarmonic (s : ℂ) : ℂ :=
  digamma (s + 1) + Real.eulerMascheroniConstant

theorem complexHarmonic_apply (s : ℂ) :
    complexHarmonic s = digamma (s + 1) + Real.eulerMascheroniConstant :=
  rfl

theorem complexHarmonic_def :
    complexHarmonic = fun s => digamma (s + 1) + Real.eulerMascheroniConstant :=
  funext complexHarmonic_apply

/-- The continuation restricts to the harmonic numbers on the natural numbers. -/
@[simp]
theorem complexHarmonic_natCast (n : ℕ) : complexHarmonic n = harmonic n := by
  rw [complexHarmonic_apply, digamma_nat_add_one, sub_add_cancel]

@[simp]
theorem complexHarmonic_zero : complexHarmonic 0 = 0 := by
  simpa using complexHarmonic_natCast 0

@[simp]
theorem complexHarmonic_one : complexHarmonic 1 = 1 := by
  simpa using complexHarmonic_natCast 1

/-- The continuation restricts to the harmonic numbers on the natural number literals. -/
@[simp]
theorem complexHarmonic_ofNat (n : ℕ) [n.AtLeastTwo] :
    complexHarmonic (ofNat(n)) = harmonic (ofNat(n)) :=
  complexHarmonic_natCast n

/-- **The recurrence** `S₁(s + 1) = S₁(s) + 1/(s + 1)`, away from the negative integers. -/
theorem complexHarmonic_add_one {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    complexHarmonic (s + 1) = complexHarmonic s + (s + 1)⁻¹ := by
  rw [complexHarmonic_apply, complexHarmonic_apply,
    digamma_apply_add_one _ (add_one_ne_neg_natCast hs)]
  ring

/-- **The iterated recurrence** `S₁(s + n) = S₁(s) + ∑_{k=1}^{n} 1/(s + k)`, away from the
negative integers. -/
theorem complexHarmonic_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) (n : ℕ) :
    complexHarmonic (s + n) = complexHarmonic s + ∑ k ∈ Finset.range n, (s + k + 1)⁻¹ := by
  rw [complexHarmonic_apply, complexHarmonic_apply, add_right_comm s (n : ℂ) 1,
    digamma_apply_add_nat (add_one_ne_neg_natCast hs)]
  simp_rw [add_right_comm s 1]
  ring

/-- **The downward recurrence** `S₁(s - 1) = S₁(s) - 1/s`, away from the non-positive integers
`0, -1, -2, …`. -/
theorem complexHarmonic_sub_one {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    complexHarmonic (s - 1) = complexHarmonic s - s⁻¹ := by
  rw [complexHarmonic_apply, complexHarmonic_apply, sub_add_cancel,
    digamma_apply_add_one s hs]
  ring

/-- **The reflection formula** `S₁(-s) = S₁(s - 1) + π cot(π s)`, for non-integer `s`. -/
theorem complexHarmonic_neg {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    complexHarmonic (-s) = complexHarmonic (s - 1) + π * cot (π * s) := by
  rw [complexHarmonic_apply, complexHarmonic_apply, sub_add_cancel, neg_add_eq_sub,
    digamma_one_sub hs]
  ring

/-- The continuation is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_complexHarmonic : Meromorphic complexHarmonic := by
  have h : Meromorphic fun s => digamma (s + 1) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.2 meromorphic_digamma
  rw [complexHarmonic_def]
  exact h.add (by fun_prop)

/-- The continuation is analytic away from the negative integers. -/
@[fun_prop]
theorem analyticAt_complexHarmonic {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    AnalyticAt ℂ complexHarmonic s := by
  rw [complexHarmonic_def]
  exact ((analyticAt_digamma (add_one_ne_neg_natCast hs)).comp_of_eq
    (f := fun z => z + 1) (by fun_prop) rfl).add analyticAt_const

@[fun_prop]
theorem continuousAt_complexHarmonic {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) :
    ContinuousAt complexHarmonic s :=
  (analyticAt_complexHarmonic hs).continuousAt

/-- The continuation is analytic away from the non-positive integers: `analyticAt_complexHarmonic`
under the hypothesis `∀ m : ℕ, s ≠ -m` that the rational factors next to `S₁(s)` need. -/
@[fun_prop]
theorem analyticAt_complexHarmonic_of_ne_neg_natCast {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    AnalyticAt ℂ complexHarmonic s :=
  analyticAt_complexHarmonic fun m h => hs (m + 1) (by push_cast; exact h)

/-- The continuation is analytic at `s = 1`. -/
@[fun_prop]
theorem analyticAt_complexHarmonic_one : AnalyticAt ℂ complexHarmonic 1 :=
  analyticAt_complexHarmonic_of_ne_neg_natCast fun m h =>
    Nat.cast_add_one_ne_zero (R := ℂ) m (by linear_combination h)

/-! ### A Lipschitz bound on a right half-plane -/

/-- **Lipschitz bound on a right half-plane.** For `a > 0` and `s`, `t` with real parts at least
`a`, `‖S₁(s) - S₁(t)‖ ≤ ‖s - t‖ / a`. -/
theorem norm_complexHarmonic_sub_le {a : ℝ} (ha : 0 < a) {s t : ℂ} (hs : a ≤ s.re)
    (ht : a ≤ t.re) : ‖complexHarmonic s - complexHarmonic t‖ ≤ ‖s - t‖ / a := by
  -- Gauss' series writes `S₁(t) - S₁(s)` as `∑ₙ (1/(s + n + 1) - 1/(t + n + 1))`. Each term is at
  -- most `‖s - t‖ / (a + n + 1)²`, which is dominated by the telescoping series
  -- `‖s - t‖ (1/(a + n) - 1/(a + n + 1))` with sum `‖s - t‖ / a`.
  have hre {z : ℂ} (hz : a ≤ z.re) (n : ℕ) : a + 1 + n ≤ (z + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith
  have hreg {z : ℂ} (hz : a ≤ z.re) (m : ℕ) : z + 1 ≠ -(m : ℂ) := fun h => by
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [m.cast_nonneg (α := ℝ)]
  have hS := (hasSum_gaussSeries (hreg ht)).sub (hasSum_gaussSeries (hreg hs))
  have hT := Real.hasSum_digamma_sub_digamma (x := a + 1) (y := a)
    (Real.ne_neg_natCast_of_pos (by linarith)) (Real.ne_neg_natCast_of_pos ha)
  rw [Real.digamma_apply_add_one (Real.ne_neg_natCast_of_pos ha), add_sub_cancel_left] at hT
  have hbound (n : ℕ) : ‖(1 / ((n : ℂ) + 1) - 1 / (t + 1 + n)) -
      (1 / ((n : ℂ) + 1) - 1 / (s + 1 + n))‖ ≤ ‖s - t‖ * (1 / (a + n) - 1 / (a + 1 + n)) := by
    have han : 0 < a + n := by positivity
    have heq : (1 / ((n : ℂ) + 1) - 1 / (t + 1 + n)) - (1 / ((n : ℂ) + 1) - 1 / (s + 1 + n)) =
        (s + 1 + n)⁻¹ - (t + 1 + n)⁻¹ := by
      ring
    have htel : 1 / (a + n) - 1 / (a + 1 + n) = 1 / ((a + n) * (a + 1 + n)) := by
      field_simp
      ring
    have hst : s + 1 + n - (t + 1 + n) = s - t := by ring
    rw [heq, htel, mul_one_div]
    refine (norm_inv_sub_inv_le_of_le_norm (by positivity) ((hre hs n).trans (re_le_norm _))
      ((hre ht n).trans (re_le_norm _))).trans ?_
    rw [hst, sq]
    gcongr
    linarith
  have h := hS.norm_le_of_bounded (hT.mul_left ‖s - t‖) hbound
  rw [complexHarmonic_apply, complexHarmonic_apply, ← norm_neg, div_eq_mul_one_div]
  convert h using 2
  ring

/-- The continued harmonic sum is Lipschitz with constant `1 / a` on the closed half-plane
`a ≤ Re s`, for `a > 0`. -/
theorem lipschitzOnWith_complexHarmonic {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith (Real.toNNReal a⁻¹) complexHarmonic {s | a ≤ s.re} := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 ha.le), inv_mul_eq_div]
  exact norm_complexHarmonic_sub_le ha hs ht

/-! ### Poles from the recurrence

For `a ≠ 0`, a function `f` analytic at `0` that obeys the recurrence
`f(s + 1) = f(s) + 1/(s + 1)^a` away from the negative integers has a pole of order `a` with
leading coefficient `-1` at every negative integer: iterating the recurrence `m + 1` times writes
`f` near `-(m + 1)` as an analytic function minus the polar term `1/(s + m + 1)^a`. This is the
pole argument shared by `complexHarmonic` (`a = 1`) and the higher single harmonic sums. -/

section Recurrence

variable {f : ℂ → ℂ} {a : ℕ}

/-- **The iterated recurrence**: a function obeying `f(s + 1) = f(s) + 1/(s + 1)^a` away from the
negative integers satisfies `f(s + n) = f(s) + ∑_{k<n} 1/(s + k + 1)^a` there. -/
theorem add_nat_eq_add_sum_of_add_one
    (hrec : ∀ s : ℂ, (∀ j : ℕ, s ≠ -(j + 1)) → f (s + 1) = f s + 1 / (s + 1) ^ a)
    {s : ℂ} (hs : ∀ j : ℕ, s ≠ -(j + 1)) (n : ℕ) :
    f (s + n) = f s + ∑ k ∈ Finset.range n, 1 / (s + k + 1) ^ a := by
  -- telescope `f(s + n) - f(s)` into the one-step increments given by the recurrence
  rw [Finset.eq_sum_range_sub (fun k : ℕ => f (s + k)) n]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k _ => ?_)
  have hsk : ∀ j : ℕ, s + k ≠ -(j + 1) := fun j h =>
    hs (j + k) (by push_cast; linear_combination h)
  rw [Nat.cast_succ, ← add_assoc, hrec _ hsk, add_sub_cancel_left]

/-- The regular part at the negative integer `-(m + 1)`: the function
`s ↦ f(s + m + 1) - ∑_{k<m} 1/(s + k + 1)^a`, which differs from `f` by the polar term
`1/(s + m + 1)^a` and is analytic at `-(m + 1)`. -/
private noncomputable def regularPart (f : ℂ → ℂ) (a m : ℕ) (s : ℂ) : ℂ :=
  f (s + (m + 1 : ℕ)) - ∑ k ∈ Finset.range m, 1 / (s + k + 1) ^ a

private theorem analyticAt_regularPart (hf : AnalyticAt ℂ f 0) (a m : ℕ) :
    AnalyticAt ℂ (regularPart f a m) (-(m + 1 : ℂ)) := by
  refine AnalyticAt.sub ?_ (Finset.analyticAt_fun_sum _ fun k hk => ?_)
  · exact hf.comp_of_eq (by fun_prop) (by push_cast; ring)
  · have hk' : -(m + 1 : ℂ) + k + 1 = k - m := by ring
    refine analyticAt_const.div (by fun_prop) (pow_ne_zero _ ?_)
    rw [hk', sub_ne_zero]
    exact_mod_cast (Finset.mem_range.1 hk).ne

/-- **The Laurent presentation from the recurrence**: a function analytic at `0` that obeys
`f(s + 1) = f(s) + 1/(s + 1)^a` away from the negative integers, with `a ≠ 0`, is
`f(s) = (s + m + 1)^(-a) g(s)` near the negative integer `-(m + 1)`, with `g` analytic there and
`g(-(m + 1)) = -1`. -/
theorem exists_presentation_neg_nat_succ_of_add_one (ha : a ≠ 0) (hf : AnalyticAt ℂ f 0)
    (hrec : ∀ s : ℂ, (∀ j : ℕ, s ≠ -(j + 1)) → f (s + 1) = f s + 1 / (s + 1) ^ a) (m : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-(m + 1 : ℂ)) ∧ g (-(m + 1 : ℂ)) = -1 ∧
      f =ᶠ[𝓝[≠] (-(m + 1 : ℂ))] fun s => (s - -(m + 1 : ℂ)) ^ (-(a : ℤ)) • g s := by
  refine ⟨fun s => (s + (m + 1)) ^ a * regularPart f a m s - 1, ?_, by simp [ha], ?_⟩
  · exact (((analyticAt_id.add analyticAt_const).pow a).mul (analyticAt_regularPart hf a m)).sub
      analyticAt_const
  · filter_upwards [eventually_forall_ne_neg_nat_succ m, self_mem_nhdsWithin] with s hs hne
    have hne' : s + (m + 1) ≠ 0 := by
      rwa [← sub_neg_eq_add, sub_ne_zero]
    have hr : f s = regularPart f a m s - 1 / (s + (m + 1)) ^ a := by
      rw [regularPart, add_nat_eq_add_sum_of_add_one hrec hs, Finset.sum_range_succ]
      ring
    rw [hr, sub_neg_eq_add, smul_eq_mul, zpow_neg, zpow_natCast]
    field_simp

/-- **Poles from the recurrence**: a function analytic at `0` that obeys
`f(s + 1) = f(s) + 1/(s + 1)^a` away from the negative integers, with `a ≠ 0`, has a pole of
order `a` at every negative integer `-(m + 1)`. -/
theorem meromorphicOrderAt_neg_nat_succ_of_add_one (ha : a ≠ 0) (hf : AnalyticAt ℂ f 0)
    (hrec : ∀ s : ℂ, (∀ j : ℕ, s ≠ -(j + 1)) → f (s + 1) = f s + 1 / (s + 1) ^ a) (m : ℕ) :
    meromorphicOrderAt f (-(m + 1 : ℂ)) = -(a : ℤ) := by
  obtain ⟨g, hg, hg₁, h⟩ := exists_presentation_neg_nat_succ_of_add_one ha hf hrec m
  have hmero : MeromorphicAt f (-(m + 1 : ℂ)) :=
    (((MeromorphicAt.id _).sub (MeromorphicAt.const _ _)).zpow _).smul hg.meromorphicAt
      |>.congr h.symm
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, meromorphicOrderAt_eq_int_iff hmero]
  exact ⟨g, hg, by rw [hg₁]; norm_num, h⟩

/-- **The leading coefficient from the recurrence**: a function analytic at `0` that obeys
`f(s + 1) = f(s) + 1/(s + 1)^a` away from the negative integers, with `a ≠ 0`, has leading
coefficient `-1` at every negative integer: `f(s) ~ -1/(s + m + 1)^a` as `s → -(m + 1)`. -/
theorem meromorphicTrailingCoeffAt_neg_nat_succ_of_add_one (ha : a ≠ 0) (hf : AnalyticAt ℂ f 0)
    (hrec : ∀ s : ℂ, (∀ j : ℕ, s ≠ -(j + 1)) → f (s + 1) = f s + 1 / (s + 1) ^ a) (m : ℕ) :
    meromorphicTrailingCoeffAt f (-(m + 1 : ℂ)) = -1 := by
  obtain ⟨g, hg, hg₁, h⟩ := exists_presentation_neg_nat_succ_of_add_one ha hf hrec m
  exact (hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (by rw [hg₁]; norm_num) h).trans hg₁

/-- The leading coefficient from the recurrence as a limit: under the hypotheses of
`meromorphicTrailingCoeffAt_neg_nat_succ_of_add_one`, `(s + m + 1)^a f(s) → -1` as
`s → -(m + 1)`. -/
theorem tendsto_pow_mul_neg_nat_succ_of_add_one (ha : a ≠ 0) (hf : AnalyticAt ℂ f 0)
    (hrec : ∀ s : ℂ, (∀ j : ℕ, s ≠ -(j + 1)) → f (s + 1) = f s + 1 / (s + 1) ^ a) (m : ℕ) :
    Tendsto (fun s => (s + (m + 1)) ^ a * f s) (𝓝[≠] (-(m + 1 : ℂ))) (𝓝 (-1)) := by
  have horder := meromorphicOrderAt_neg_nat_succ_of_add_one ha hf hrec m
  -- a pole of order `a ≠ 0` makes `f` meromorphic there, so Mathlib's trailing-coefficient limit
  -- `(s + m + 1)^a f(s) → meromorphicTrailingCoeffAt f (-(m + 1))` applies
  have hmero : MeromorphicAt f (-(m + 1 : ℂ)) :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [horder]; simpa using ha)
  have ht := hmero.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [horder, meromorphicTrailingCoeffAt_neg_nat_succ_of_add_one ha hf hrec m] at ht
  refine ht.congr fun s => ?_
  simp only [Pi.smul_apply', Pi.pow_apply, smul_eq_mul, sub_neg_eq_add,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.untop₀_coe, neg_neg, zpow_natCast]

end Recurrence

/-- `complexHarmonic` is analytic at `0`, the base point of its pole argument. -/
private theorem analyticAt_complexHarmonic_zero : AnalyticAt ℂ complexHarmonic 0 :=
  analyticAt_complexHarmonic zero_ne_neg_natCast_add_one

/-- The recurrence of `complexHarmonic` in the form `1/(s + 1)^1` of the pole argument. -/
private theorem complexHarmonic_add_one' (s : ℂ) (hs : ∀ j : ℕ, s ≠ -(j + 1)) :
    complexHarmonic (s + 1) = complexHarmonic s + 1 / (s + 1) ^ 1 := by
  simpa using complexHarmonic_add_one hs

/-- The meromorphic trailing coefficient of `complexHarmonic` at the negative integer
`-(m + 1)` is `-1`. -/
theorem meromorphicTrailingCoeffAt_complexHarmonic_neg_nat_succ (m : ℕ) :
    meromorphicTrailingCoeffAt complexHarmonic (-(m + 1 : ℂ)) = -1 :=
  meromorphicTrailingCoeffAt_neg_nat_succ_of_add_one one_ne_zero analyticAt_complexHarmonic_zero
    complexHarmonic_add_one' m

/-- **The pole structure**: the continuation has a simple pole at every negative integer. -/
theorem meromorphicOrderAt_complexHarmonic_neg_nat_succ (m : ℕ) :
    meromorphicOrderAt complexHarmonic (-(m + 1 : ℂ)) = -1 := by
  simpa using meromorphicOrderAt_neg_nat_succ_of_add_one one_ne_zero
    analyticAt_complexHarmonic_zero complexHarmonic_add_one' m

/-- **The residue** of the continuation at every negative integer is `-1`:
`(s + m + 1) S₁(s) → -1` as `s → -(m + 1)`. -/
theorem tendsto_mul_complexHarmonic_neg_nat_succ (m : ℕ) :
    Tendsto (fun s => (s + (m + 1)) * complexHarmonic s) (𝓝[≠] (-(m + 1 : ℂ))) (𝓝 (-1)) := by
  simpa using tendsto_pow_mul_neg_nat_succ_of_add_one one_ne_zero
    analyticAt_complexHarmonic_zero complexHarmonic_add_one' m

end EpsilonEridani
