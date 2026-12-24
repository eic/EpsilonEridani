/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import EpsilonEridani.Mathematics.SpecialFunctions.Gamma.Digamma.Extensions
import EpsilonEridani.Mathematics.Analysis.Complex.RightHalfPlane
import TauCeti.Analysis.MellinTransform.Basic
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
* it is Lipschitz on every closed right half-plane `a ≤ Re s` with `a > -1`;
* on the half-plane `Re s > -1` it is Gauss's integral `S₁(s) = ∫₀¹ (1 - z ^ s) / (1 - z) dz`,
  which continues the finite geometric-sum formula `S₁(n) = ∫₀¹ (1 - z ^ n) / (1 - z) dz`.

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
  on the closed half-plane `a ≤ Re s`, `a > -1`, the continuation is Lipschitz with constant
  `1/(a + 1) + 1/(a + 1)²`.
* `EpsilonEridani.analyticAt_complexHarmonic`: analyticity away from the negative integers, with
  `analyticAt_complexHarmonic_of_ne_neg_natCast` for the hypothesis form excluding all
  non-positive integers and `analyticAt_complexHarmonic_one` at `s = 1`.
* `EpsilonEridani.meromorphicTrailingCoeffAt_complexHarmonic_neg_nat_succ`:
  the trailing coefficient at each negative integer is `-1`.
* `EpsilonEridani.meromorphicOrderAt_complexHarmonic_neg_nat_succ` and
  `EpsilonEridani.tendsto_mul_complexHarmonic_neg_nat_succ`: a simple pole with residue `-1`
  at each negative integer.
* `EpsilonEridani.complexHarmonic_eq_integral`: Gauss's integral representation
  `S₁(s) = ∫₀¹ (1 - z ^ s) / (1 - z) dz` for `Re s > -1`, whose integrand is integrable there
  (`intervalIntegrable_one_sub_cpow_div_one_sub`).
* `EpsilonEridani.integral_cpow_sub_one_sub_one_div_one_sub`: its form
  `∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz = -S₁(N - 1)` for `Re N > 0`, the moment of the plus
  distribution `[1 / (1 - z)]₊` at a complex index.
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

* NIST Digital Library of Mathematical Functions, §5.9(i), eq. 5.9.16, for Gauss's integral. It
  is derived here from its form on `(1, ∞)`, TauCeti's
  `Complex.digamma_add_eulerMascheroniConstant_eq_integral`, by the substitution `z ↦ 1 / z`.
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

/-- **Lipschitz bound on a right half-plane.** For `a > -1` and `s`, `t` with real parts at least
`a`, `‖S₁(s) - S₁(t)‖ ≤ (1/(a + 1) + 1/(a + 1)²) ‖s - t‖`. -/
theorem norm_complexHarmonic_sub_le {a : ℝ} (ha : -1 < a) {s t : ℂ} (hs : a ≤ s.re)
    (ht : a ≤ t.re) :
    ‖complexHarmonic s - complexHarmonic t‖ ≤ (1 / (a + 1) + 1 / (a + 1) ^ 2) * ‖s - t‖ := by
  -- Gauss' series writes `S₁(t) - S₁(s)` as `∑ₙ ((s + n + 1)⁻¹ - (t + n + 1)⁻¹)`. The `n`-th term
  -- is at most `‖s - t‖ / (a + n + 1)²`. The `n = 0` term is kept as it is, and for `n ≥ 1` the
  -- bound is dominated by the telescoping series `‖s - t‖ (1/(a + n) - 1/(a + n + 1))` with sum
  -- `‖s - t‖ / (a + 1)`.
  have ha1 : 0 < a + 1 := by linarith
  have hre {z : ℂ} (hz : a ≤ z.re) (n : ℕ) : a + 1 + n ≤ (z + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith
  have hreg {z : ℂ} (hz : a ≤ z.re) : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) :=
    ne_neg_natCast_of_re_pos (by simp only [add_re, one_re]; linarith)
  -- The `n`-th term of the difference of the two Gauss series.
  set g : ℕ → ℂ := fun n => (1 / ((n : ℂ) + 1) - 1 / (t + 1 + n)) -
    (1 / ((n : ℂ) + 1) - 1 / (s + 1 + n)) with hg
  have hterm (n : ℕ) : ‖g n‖ ≤ ‖s - t‖ / (a + 1 + n) ^ 2 := by
    have heq : g n = (s + 1 + n)⁻¹ - (t + 1 + n)⁻¹ := by
      rw [hg]
      ring
    rw [heq, ← show s + 1 + n - (t + 1 + n) = s - t by ring]
    exact norm_inv_sub_inv_le_of_le_re (by positivity) (hre hs n) (hre ht n)
  have hS : HasSum (fun n => g (n + 1)) (complexHarmonic t - complexHarmonic s - g 0) := by
    have h := (hasSum_gaussSeries (hreg ht)).sub (hasSum_gaussSeries (hreg hs))
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
    exact h
  have hT := Real.hasSum_digamma_sub_digamma (x := a + 1 + 1) (y := a + 1)
    (Real.ne_neg_natCast_of_pos (by linarith)) (Real.ne_neg_natCast_of_pos ha1)
  rw [Real.digamma_apply_add_one (Real.ne_neg_natCast_of_pos ha1), add_sub_cancel_left] at hT
  have hbound (n : ℕ) : ‖g (n + 1)‖ ≤ ‖s - t‖ * (1 / (a + 1 + n) - 1 / (a + 1 + 1 + n)) := by
    refine (hterm (n + 1)).trans ?_
    have han : 0 < a + 1 + n := by positivity
    have htel : 1 / (a + 1 + n) - 1 / (a + 1 + 1 + n) = 1 / ((a + 1 + n) * (a + 1 + 1 + n)) := by
      field_simp
      ring
    rw [htel, mul_one_div, sq]
    push_cast
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith)
  have htail : ‖complexHarmonic t - complexHarmonic s - g 0‖ ≤ ‖s - t‖ * (1 / (a + 1)) :=
    hS.norm_le_of_bounded (hT.mul_left ‖s - t‖) hbound
  have h0 : ‖g 0‖ ≤ ‖s - t‖ / (a + 1) ^ 2 := by
    have h := hterm 0
    rwa [Nat.cast_zero, add_zero] at h
  rw [norm_sub_rev]
  calc ‖complexHarmonic t - complexHarmonic s‖
      ≤ ‖g 0‖ + ‖complexHarmonic t - complexHarmonic s - g 0‖ := norm_le_insert' _ _
    _ ≤ ‖s - t‖ / (a + 1) ^ 2 + ‖s - t‖ * (1 / (a + 1)) := add_le_add h0 htail
    _ = (1 / (a + 1) + 1 / (a + 1) ^ 2) * ‖s - t‖ := by ring

/-- The continued harmonic sum is Lipschitz with constant `1/(a + 1) + 1/(a + 1)²` on the closed
half-plane `a ≤ Re s`, for `a > -1`. -/
theorem lipschitzOnWith_complexHarmonic {a : ℝ} (ha : -1 < a) :
    LipschitzOnWith (Real.toNNReal (1 / (a + 1) + 1 / (a + 1) ^ 2)) complexHarmonic
      {s | a ≤ s.re} :=
  LipschitzOnWith.of_dist_le' fun s hs t ht => by
    rw [dist_eq_norm, dist_eq_norm]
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

/-! ### Gauss's integral representation -/

section GaussIntegral

open MeasureTheory

/-- The substitution `z ↦ 1 / z` carries the integrand `(1 - z ^ s) / (1 - z)` on `(0, 1]`, with
the Jacobian `z⁻²`, to the integrand of Gauss's integral for `ψ(s + 1)` on `(1, ∞)`. -/
private theorem cpow_neg_two_smul_one_sub_inv_cpow_div {s : ℂ} {t : ℝ} (ht : 1 < t) :
    (t : ℂ) ^ (-(1 : ℂ) - 1) • ((1 - ((t⁻¹ : ℝ) : ℂ) ^ s) / (1 - ((t⁻¹ : ℝ) : ℂ))) =
      ((t : ℂ)⁻¹ - (t : ℂ) ^ (-(s + 1))) / ((t : ℂ) - 1) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have ht1 : (t : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.2 ht).ne'
  have hu : (t : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl ht0)
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (by linarith)]; exact Real.pi_pos.ne),
    show -(1 : ℂ) - 1 = -2 by norm_num]
  simp only [neg_add, cpow_add _ _ ht0, cpow_neg, cpow_one, cpow_two, smul_eq_mul]
  field_simp

/-- The integrand `(1 - z ^ s) / (1 - z)` of Gauss's integral for `S₁(s)` is integrable on the
unit interval when `Re s > -1`: the removable singularity at `z = 1` costs nothing, and the
power `z ^ s` is integrable at `z = 0`. -/
theorem intervalIntegrable_one_sub_cpow_div_one_sub {s : ℂ} (hs : -1 < s.re) :
    IntervalIntegrable (fun z : ℝ => (1 - (z : ℂ) ^ s) / (1 - z)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((TauCeti.integrableOn_Ioc_cpow_smul_iff_integrableOn_Ioi_comp_inv
    (fun z : ℝ => (1 - (z : ℂ) ^ s) / (1 - z)) 1).2
    ((integrableOn_inv_sub_cpow_neg_div_sub_one (s := s + 1) (by simp; linarith)).congr_fun
      (fun t ht => (cpow_neg_two_smul_one_sub_inv_cpow_div ht).symm) measurableSet_Ioi)).congr_fun
    (fun z _ => ?_) measurableSet_Ioc
  simp

/-- **Gauss's integral** for the first harmonic sum: on the half-plane `Re s > -1`,
`S₁(s) = ∫₀¹ (1 - z ^ s) / (1 - z) dz`. At a natural number `n` the integrand is the geometric
sum `1 + z + ⋯ + z ^ (n - 1)` and the integral is `harmonic n`; the integral continues that
formula analytically, and this theorem identifies the continuation with `complexHarmonic`. -/
theorem complexHarmonic_eq_integral {s : ℂ} (hs : -1 < s.re) :
    complexHarmonic s = ∫ z in (0 : ℝ)..1, (1 - (z : ℂ) ^ s) / (1 - z) := by
  have h := TauCeti.integral_Ioc_cpow_smul_eq_integral_Ioi_comp_inv
    (fun z : ℝ => (1 - (z : ℂ) ^ s) / (1 - z)) 1
  simp only [sub_self, cpow_zero, one_smul] at h
  rw [intervalIntegral.integral_of_le zero_le_one, h,
    setIntegral_congr_fun measurableSet_Ioi fun t ht => cpow_neg_two_smul_one_sub_inv_cpow_div ht,
    ← digamma_add_eulerMascheroniConstant_eq_integral (by simp; linarith), complexHarmonic_apply]

/-- **The moments of `[1 / (1 - z)]₊` at a complex index.** For `Re N > 0`,
`∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz = -S₁(N - 1)`. This is the pairing of the plus distribution
`[1 / (1 - z)]₊` with `z ^ (N - 1)`, the form in which it enters the Mellin transform of a
convolution with a kernel in normal form; at natural `N` it is `-harmonic (N - 1)`. -/
theorem integral_cpow_sub_one_sub_one_div_one_sub {N : ℂ} (hN : 0 < N.re) :
    ∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z) = -complexHarmonic (N - 1) := by
  rw [complexHarmonic_eq_integral (by simpa using hN), ← intervalIntegral.integral_neg]
  congr 1 with z
  ring

end GaussIntegral

end EpsilonEridani
