/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Distribution.PlusFunctional.Basic
public import EpsilonEridani.Mathematics.HarmonicSum.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.LogPower

/-!
# Logarithmic plus distributions

The endpoint terms of perturbative coefficient functions include the distributions
`[log^k (1 - z) / (1 - z)]₊`. For every nonnegative integer `k`, subtraction of the
endpoint value of the test function gives an integrable expression under the same one-sided
Lipschitz hypothesis as for `plusOneMinus`. The pairing is bounded by `k!` times that
Lipschitz constant, and its polynomial moments are finite sums of logarithmic weight integrals,
equal to `(-1) ^ (k + 1) k!` times the nested harmonic sums `S_{1,…,1}(n)` of depth `k + 1`
(`plusLogOneMinus_pow_eq_harmonicSum`).
Like every plus distribution it depends only on the values of the test function on `(0, 1]`
(`dependsOn_plusLogOneMinus`).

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

/-- `[log^k (1 - z) / (1 - z)]₊` depends only on the values of the test function on `(0, 1]`. -/
theorem dependsOn_plusLogOneMinus (k : ℕ) : DependsOn (plusLogOneMinus k) (Ioc 0 1) :=
  fun _ _ h => by
    rw [plusLogOneMinus_def, plusLogOneMinus_def]
    exact dependsOn_plusFunctional _ h

/-- At logarithmic order zero, the distribution is `[1 / (1 - z)]₊`. -/
@[simp high] -- Prefer the harmonic-number moments at logarithmic order zero.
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

/-- The logarithmic plus kernel, multiplied by the endpoint weight `1 - z`, is integrable.
This is the kernel hypothesis of the generic plus-functional convergence and boundedness
theorems. -/
theorem intervalIntegrable_log_one_sub_pow_div_one_sub_mul_one_sub (k : ℕ) :
    IntervalIntegrable (fun z : ℝ => log (1 - z) ^ k / (1 - z) * (1 - z)) volume 0 1 := by
  have hlog : IntervalIntegrable (fun z : ℝ => log (1 - z) ^ k) volume 0 1 := by
    simpa using intervalIntegrable_one_sub_pow_mul_log_one_sub_pow 0 k
  refine hlog.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz.symm)]

/-- The form of `intervalIntegrable_log_one_sub_pow_div_one_sub_mul_one_sub` on the half-open
interval `(0, 1]`. -/
theorem integrableOn_log_one_sub_pow_div_one_sub_mul_one_sub (k : ℕ) :
    IntegrableOn (fun z : ℝ => log (1 - z) ^ k / (1 - z) * (1 - z)) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegrable_log_one_sub_pow_div_one_sub_mul_one_sub k)

/-- Subtracting the endpoint value from an a.e.-strongly-measurable test function with a
one-sided Lipschitz bound makes the entire logarithmic plus integrand integrable. -/
theorem intervalIntegrable_plusLogOneMinus_integrand (k : ℕ) {φ : ℝ → ℝ} {L : ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 1)))
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    IntervalIntegrable (fun z => log (1 - z) ^ k / (1 - z) * (φ z - φ 1)) volume 0 1 := by
  exact intervalIntegrable_plusFunctional_integrand
    (intervalIntegrable_log_one_sub_pow_div_one_sub_mul_one_sub k) hφm hφ

/-- The logarithmic plus pairing commutes with scaling of the test function. -/
@[simp]
theorem plusLogOneMinus_const_mul (k : ℕ) (c : ℝ) (φ : ℝ → ℝ) :
    plusLogOneMinus k (fun z => c * φ z) = c * plusLogOneMinus k φ := by
  simp only [plusLogOneMinus_def, plusFunctional_const_mul_right]

/-- The logarithmic plus pairing is homogeneous on arbitrary test functions, in the
scalar-multiplication form of `plusLogOneMinus_const_mul`. -/
@[simp]
theorem plusLogOneMinus_apply_smul (k : ℕ) (c : ℝ) (φ : ℝ → ℝ) :
    plusLogOneMinus k (c • φ) = c * plusLogOneMinus k φ := by
  rw [plusLogOneMinus_def, plusLogOneMinus_def, plusFunctional_apply_smul]

/-- The logarithmic plus pairing is additive in the test function, provided both integrands
converge (for instance under `intervalIntegrable_plusLogOneMinus_integrand`). -/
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
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    |plusLogOneMinus k φ| ≤ L * k.factorial := by
  rw [plusLogOneMinus_def]
  refine (abs_plusFunctional_le
    (intervalIntegrable_log_one_sub_pow_div_one_sub_mul_one_sub k) hφ).trans_eq ?_
  congr 1
  calc
    (∫ z in (0 : ℝ)..1, |log (1 - z) ^ k / (1 - z)| * (1 - z)) =
        ∫ z in (0 : ℝ)..1, (-log (1 - z)) ^ k := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro z hz
      have ht : 0 < 1 - z := sub_pos.mpr hz.2
      have hlogle : log (1 - z) ≤ 0 := log_nonpos ht.le (by linarith [hz.1])
      simp only [abs_div, abs_pow, abs_of_nonpos hlogle, abs_of_pos ht, div_mul_cancel₀ _ ht.ne']
    _ = k.factorial := by
      simpa using integral_one_sub_pow_mul_neg_log_one_sub_pow 0 k

private theorem logOneMinus_integrand_one_sub_pow_succ_ae (k j : ℕ) :
    (fun z : ℝ => log (1 - z) ^ k / (1 - z) * ((1 - z) ^ (j + 1) - (1 - 1) ^ (j + 1)))
      =ᵐ[volume] fun z => (1 - z) ^ j * log (1 - z) ^ k := by
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz
  simp only [sub_self, zero_pow (Nat.succ_ne_zero j), sub_zero, pow_succ]
  field_simp [sub_ne_zero.mpr hz.symm]

/-- The pairing with `(1 - z)^(j + 1)` is the logarithmic weight moment
`(-1)^k k! / (j + 1)^(k + 1)`. These shifted monomials vanish at the subtraction point. -/
@[simp]
theorem plusLogOneMinus_one_sub_pow_succ (k j : ℕ) :
    plusLogOneMinus k (fun z => (1 - z) ^ (j + 1)) =
      (-1 : ℝ) ^ k * k.factorial / (j + 1 : ℝ) ^ (k + 1) := by
  rw [plusLogOneMinus_def, plusFunctional_def]
  rw [intervalIntegral.integral_congr_ae
    ((logOneMinus_integrand_one_sub_pow_succ_ae k j).mono fun _ hz _ => hz),
    integral_one_sub_pow_mul_log_one_sub_pow]

/-- The `n`-th monomial moment of the logarithmic plus distribution, obtained by expanding
`z^n = (1 - (1 - z))^n`. The constant term cancels under the plus prescription. In closed form
the moment is a nested harmonic sum, `plusLogOneMinus_pow_eq_harmonicSum`. -/
theorem plusLogOneMinus_pow (k n : ℕ) :
    plusLogOneMinus k (fun z => z ^ n) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * n.choose (j + 1) *
        ((-1 : ℝ) ^ k * k.factorial / (j + 1 : ℝ) ^ (k + 1)) := by
  rw [plusLogOneMinus_def, plusFunctional_pow_eq_sum_one_sub_pow_succ]
  · simp only [← plusLogOneMinus_def, plusLogOneMinus_one_sub_pow_succ]
  · intro j _
    simpa only [sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero] using
      (intervalIntegrable_one_sub_pow_mul_log_one_sub_pow j k).congr_ae
      (ae_restrict_of_ae (logOneMinus_integrand_one_sub_pow_succ_ae k j).symm)

/-- **The moments of `[log^k (1 - z) / (1 - z)]₊` are nested harmonic sums**: the `n`-th monomial
moment is `(-1) ^ (k + 1) k! S_{1,…,1}(n)`, with `k + 1` indices equal to `1`. At `k = 1` it is
`S₁,₁(n) = ∑_{i ≤ n} H_i / i = (H_n² + ∑_{i ≤ n} 1 / i²) / 2`. The binomial form is
`plusLogOneMinus_pow`. -/
@[simp]
theorem plusLogOneMinus_pow_eq_harmonicSum (k n : ℕ) :
    plusLogOneMinus k (fun z => z ^ n) =
      (-1 : ℝ) ^ (k + 1) * k.factorial * harmonicSum (List.replicate (k + 1) 1) n := by
  rw [plusLogOneMinus_pow, harmonicSum_replicate_one_eq_sum_range_choose]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end EpsilonEridani
