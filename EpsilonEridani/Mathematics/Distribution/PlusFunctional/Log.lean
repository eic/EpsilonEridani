/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Distribution.PlusFunctional.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.LogPower

/-!
# Logarithmic plus distributions

The endpoint terms of perturbative coefficient functions include the distributions
`[log^k (1 - z) / (1 - z)]₊`. For every nonnegative integer `k`, subtraction of the
endpoint value of the test function gives an integrable expression under the same one-sided
Lipschitz hypothesis as for `plusOneMinus`. The pairing is bounded by `k!` times that
Lipschitz constant, and its polynomial moments are finite sums of logarithmic weight integrals.

The logarithmic weight integrals are evaluated using
`TauCeti.integral_pow_mul_log_pow` and `TauCeti.integral_pow_mul_neg_log_pow`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral Real

namespace EpsilonEridani

/-- The logarithmic plus distribution `[log^k (1 - z) / (1 - z)]₊`, paired with `φ`.
Its integral converges for the test functions in
`intervalIntegrable_plusLogOneMinus_integrand`. -/
def plusLogOneMinus (k : ℕ) (φ : ℝ → ℝ) : ℝ :=
  plusFunctional (fun z => log (1 - z) ^ k / (1 - z)) φ

/-- Express the logarithmic plus distribution in terms of the plus prescription. -/
theorem plusLogOneMinus_def (k : ℕ) (φ : ℝ → ℝ) :
    plusLogOneMinus k φ = plusFunctional (fun z => log (1 - z) ^ k / (1 - z)) φ :=
  (rfl)

/-- At logarithmic order zero, the distribution is `[1 / (1 - z)]₊`. -/
@[simp]
theorem plusLogOneMinus_zero : plusLogOneMinus 0 = plusOneMinus := by
  funext φ
  simp [plusLogOneMinus_def, plusOneMinus_def, one_div]

/-- The logarithmic plus distribution depends only on the almost-everywhere class of the
test function on `(0, 1]` together with its value at `1`. -/
theorem plusLogOneMinus_congr_ae (k : ℕ) {φ ψ : ℝ → ℝ}
    (h : φ =ᵐ[volume.restrict (Ioc 0 1)] ψ) (h1 : φ 1 = ψ 1) :
    plusLogOneMinus k φ = plusLogOneMinus k ψ := by
  simp only [plusLogOneMinus_def]
  exact plusFunctional_congr_ae_right _ h h1

/-- The logarithmic plus distributions annihilate constants. -/
@[simp]
theorem plusLogOneMinus_const (k : ℕ) (c : ℝ) : plusLogOneMinus k (fun _ => c) = 0 := by
  rw [plusLogOneMinus_def, plusFunctional_const_right]

/-- Subtracting the endpoint value from an a.e.-strongly-measurable test function with a
one-sided Lipschitz bound makes the entire logarithmic plus integrand integrable. -/
theorem intervalIntegrable_plusLogOneMinus_integrand (k : ℕ) {φ : ℝ → ℝ} {L : ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 1)))
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    IntervalIntegrable (fun z => log (1 - z) ^ k / (1 - z) * (φ z - φ 1)) volume 0 1 := by
  refine intervalIntegrable_plusFunctional_integrand ?_ hφm hφ
  have hlog : IntervalIntegrable (fun t : ℝ => log t ^ k) volume 0 1 := by
    simpa using TauCeti.intervalIntegrable_pow_mul_log_pow 0 k (a := 0) (b := 1)
  have hreflect := (hlog.comp_sub_left 1).symm
  simp only [sub_self, sub_zero] at hreflect
  refine hreflect.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz.symm)]

/-- The logarithmic plus pairing commutes with scaling of the test function. -/
@[simp]
theorem plusLogOneMinus_const_mul (k : ℕ) (c : ℝ) (φ : ℝ → ℝ) :
    plusLogOneMinus k (fun z => c * φ z) = c * plusLogOneMinus k φ := by
  simp only [plusLogOneMinus_def, plusFunctional_const_mul_right]

/-- The logarithmic plus pairing is additive on test functions with integrable subtracted
integrands. In particular, the endpoint Lipschitz condition guarantees these hypotheses. -/
theorem plusLogOneMinus_add (k : ℕ) {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => log (1 - z) ^ k / (1 - z) * (φ z - φ 1)) volume 0 1)
    (hψ : IntervalIntegrable (fun z => log (1 - z) ^ k / (1 - z) * (ψ z - ψ 1)) volume 0 1) :
    plusLogOneMinus k (fun z => φ z + ψ z) = plusLogOneMinus k φ + plusLogOneMinus k ψ := by
  simp only [plusLogOneMinus_def]
  exact plusFunctional_add_right hφ hψ

/-- The multiplication identity for the logarithmic plus distribution moves the multiplier
to its endpoint value and leaves an ordinary integral, provided both integrands converge. -/
theorem plusLogOneMinus_mul (k : ℕ) {g φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => log (1 - z) ^ k / (1 - z) * (φ z - φ 1)) volume 0 1)
    (hg : IntervalIntegrable (fun z => log (1 - z) ^ k / (1 - z) * (g z - g 1) * φ z) volume 0 1) :
    plusLogOneMinus k (fun z => g z * φ z) =
      g 1 * plusLogOneMinus k φ +
        ∫ z in (0 : ℝ)..1, log (1 - z) ^ k / (1 - z) * (g z - g 1) * φ z := by
  simp only [plusLogOneMinus_def]
  exact plusFunctional_mul_right hφ hg

/-- The endpoint Lipschitz bound controls the logarithmic plus pairing by `L * k!`. -/
theorem abs_plusLogOneMinus_le (k : ℕ) {φ : ℝ → ℝ} {L : ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 1)))
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    |plusLogOneMinus k φ| ≤ L * k.factorial := by
  have hlog : IntervalIntegrable (fun t : ℝ => (-log t) ^ k) volume 0 1 := by
    simpa using TauCeti.intervalIntegrable_pow_mul_neg_log_pow 0 k (a := 0) (b := 1)
  have hreflect : IntervalIntegrable (fun z : ℝ => (-log (1 - z)) ^ k) volume 0 1 := by
    simpa using (hlog.comp_sub_left 1).symm
  have hint := intervalIntegrable_plusLogOneMinus_integrand k hφm hφ
  rw [plusLogOneMinus_def, plusFunctional_def]
  refine (abs_integral_le_integral_abs zero_le_one).trans ?_
  have hbound : ∀ᵐ z ∂volume.restrict (Ioc 0 1),
      |log (1 - z) ^ k / (1 - z) * (φ z - φ 1)| ≤ L * (-log (1 - z)) ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hφ,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz hφz hne
    have ht : 0 < 1 - z := sub_pos.mpr (lt_of_le_of_ne hz.2 hne)
    have hlogle : log (1 - z) ≤ 0 := log_nonpos ht.le (by linarith [hz.1])
    rw [abs_mul, abs_div, abs_pow, abs_of_nonpos hlogle, abs_of_pos ht]
    calc
      (-log (1 - z)) ^ k / (1 - z) * |φ z - φ 1| ≤
          (-log (1 - z)) ^ k / (1 - z) * (L * (1 - z)) :=
        mul_le_mul_of_nonneg_left hφz (div_nonneg (pow_nonneg (neg_nonneg.mpr hlogle) _) ht.le)
      _ = L * (-log (1 - z)) ^ k := by field_simp
  have hmono : (∫ z in (0 : ℝ)..1, |log (1 - z) ^ k / (1 - z) * (φ z - φ 1)|) ≤
      ∫ z in (0 : ℝ)..1, L * (-log (1 - z)) ^ k := by
    simp only [integral_of_le zero_le_one]
    exact setIntegral_mono_ae_restrict hint.abs.1 (hreflect.const_mul L).1 hbound
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_comp_sub_left (fun t : ℝ => (-log t) ^ k) 1]
  simp only [sub_self, sub_zero]
  have hmoment : (∫ t in (0 : ℝ)..1, (-log t) ^ k) = k.factorial := by
    simpa using TauCeti.integral_pow_mul_neg_log_pow 0 k
  rw [hmoment]

/-- The pairing with `(1 - z)^(j + 1)` is the logarithmic weight moment
`(-1)^k k! / (j + 1)^(k + 1)`. These shifted monomials vanish at the subtraction point. -/
theorem plusLogOneMinus_one_sub_pow_succ (k j : ℕ) :
    plusLogOneMinus k (fun z => (1 - z) ^ (j + 1)) =
      (-1 : ℝ) ^ k * k.factorial / (j + 1 : ℝ) ^ (k + 1) := by
  rw [plusLogOneMinus_def, plusFunctional_def]
  have hmoment : (∫ z in (0 : ℝ)..1,
      log (1 - z) ^ k / (1 - z) * ((1 - z) ^ (j + 1) - (1 - 1) ^ (j + 1))) =
      ∫ z in (0 : ℝ)..1, (1 - z) ^ j * log (1 - z) ^ k := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz _
    simp only [sub_self, zero_pow (Nat.succ_ne_zero j), sub_zero, pow_succ]
    field_simp [sub_ne_zero.mpr hz.symm]
  rw [hmoment, integral_comp_sub_left (fun t : ℝ => t ^ j * log t ^ k) 1]
  simpa using TauCeti.integral_pow_mul_log_pow j k

/-- The `n`-th monomial moment of the logarithmic plus distribution, obtained by expanding
`z^n = (1 - (1 - z))^n`. The constant term cancels under the plus prescription. -/
theorem plusLogOneMinus_pow (k n : ℕ) :
    plusLogOneMinus k (fun z => z ^ n) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * n.choose (j + 1) *
        ((-1 : ℝ) ^ k * k.factorial / (j + 1 : ℝ) ^ (k + 1)) := by
  have hpoly (z : ℝ) : z ^ n - 1 =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * n.choose (j + 1) *
        (1 - z) ^ (j + 1) := by
    have hz : z = -(1 - z) + 1 := by ring
    nth_rw 1 [hz]
    rw [add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_pow]
    ring
  rw [plusLogOneMinus_def, plusFunctional_def]
  have hcalc : (∫ z in (0 : ℝ)..1, log (1 - z) ^ k / (1 - z) * (z ^ n - 1 ^ n)) =
      ∫ z in (0 : ℝ)..1, ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (j + 1) * n.choose (j + 1) * ((1 - z) ^ j * log (1 - z) ^ k) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz _
    simp only [one_pow, hpoly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ (1 - z)]
    field_simp [sub_ne_zero.mpr hz.symm]
  rw [hcalc, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,
      integral_comp_sub_left (fun t : ℝ => t ^ j * log t ^ k) 1]
    simp [TauCeti.integral_pow_mul_log_pow]
  · intro j _
    have h := TauCeti.intervalIntegrable_pow_mul_log_pow j k (a := 0) (b := 1)
    have hr : IntervalIntegrable (fun z : ℝ => (1 - z) ^ j * log (1 - z) ^ k) volume 0 1 := by
      simpa using (h.comp_sub_left 1).symm
    exact hr.const_mul _

end EpsilonEridani
