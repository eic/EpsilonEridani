/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import EpsilonEridani.Mathematics.Probability.ConditionalProbabilityExtensions
import EpsilonEridani.Mathematics.Probability.Moments.ConvolutionPowerExtensions
import TauCeti.Probability.ConditionalProbability

/-!
# Second and fourth moments of the norm of a compound Poisson law

A compound Poisson law with a finite jump intensity `ν` on a real inner product space is
`compoundPoissonMeasure (ν univ).toNNReal (cond ν univ)`: the number of jumps is Poisson with mean
the total mass of `ν`, and the jumps are independent with law the normalisation of `ν`. Its
moments are polynomials in the moments of `ν` itself, without normalisation:

* `E‖X‖² = ∫ ‖x‖² ∂ν + ‖∫ x ∂ν‖²`;
* `E‖X‖⁴ = ∫ ‖x‖⁴ ∂ν + (∫ ‖x‖² ∂ν)² + 2 ∫∫ ⟪x, y⟫² ∂ν ∂ν` when `∫ x ∂ν = 0`.

The last two terms of the fourth moment are those of the centred Gaussian law with the same second
moments, so for a centred intensity `∫ ‖x‖⁴ ∂ν` is the excess over that Gaussian law.

## Main results

* `EpsilonEridani.integral_compoundPoissonMeasure_of_forall_integral_convolutionPower`: an
  integrable observable whose mean under the `n`-th convolution power of the jump law is
  `n a + n (n - 1) b` has mean `r a + r² b` under the compound Poisson law of rate `r`.
* `EpsilonEridani.integral_norm_sq_compoundPoissonMeasure`,
  `EpsilonEridani.integral_norm_pow_four_compoundPoissonMeasure_of_integral_eq_zero`: the
  moments in terms of the rate and the jump law.
* `EpsilonEridani.memLp_id_compoundPoissonMeasure_cond`: the moments of order `p < ∞` are finite
  if those of the finite jump intensity are.
* `EpsilonEridani.integral_id_compoundPoissonMeasure_cond`: the Bochner integral of `x` under the
  law is that under the finite jump intensity. In a complete space, and for an intensity with a
  finite first moment, this is the mean of the law.
* `EpsilonEridani.integral_norm_sq_compoundPoissonMeasure_cond`,
  `EpsilonEridani.integral_norm_pow_four_compoundPoissonMeasure_cond_of_integral_eq_zero`:
  the moments in terms of the finite jump intensity.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace EpsilonEridani

section Rate

/-- If the integral of `f` under the `n`-th convolution power of the jump law is
`n a + n (n - 1) b`, then its integral under the compound Poisson law of rate `r` is `r a + r² b`,
provided that `f` is integrable under that law: the mean number of jumps is `r`, and the mean number
of ordered pairs of distinct jumps is `r²`. -/
theorem integral_compoundPoissonMeasure_of_forall_integral_convolutionPower {α : Type*}
    [MeasurableSpace α] [AddMonoid α] {μ : Measure α} {r : ℝ≥0} {f : α → ℝ}
    (hf : Integrable f (compoundPoissonMeasure r μ)) {a b : ℝ}
    (h : ∀ n : ℕ, ∫ x, f x ∂μ.convolutionPower n = n * a + n * (n - 1) * b) :
    ∫ x, f x ∂compoundPoissonMeasure r μ = r * a + r ^ 2 * b := by
  have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using integrable_natCast_rpow_poissonMeasure r 1
  have h2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
    simpa using integrable_natCast_rpow_poissonMeasure r 2
  have hsq := integral_sq_map_cast_poissonMeasure r
  rw [integral_map (by fun_prop) (by fun_prop)] at hsq
  rw [compoundPoissonMeasure_def] at hf ⊢
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hf]
  have hpoly (n : ℕ) : (n : ℝ) * a + n * (n - 1) * b = n * (a - b) + n ^ 2 * b := by ring
  simp_rw [h, hpoly]
  rw [integral_add (h1.mul_const _) (h2.mul_const _), integral_mul_const, integral_mul_const,
    integral_natCast_poissonMeasure, hsq]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- The second moment of the norm under a compound Poisson law of rate `r` with jump law `μ` is
`r E‖X‖² + r² ‖E X‖²`. -/
theorem integral_norm_sq_compoundPoissonMeasure (hμ : MemLp id 2 μ) (r : ℝ≥0) :
    ∫ x, ‖x‖ ^ 2 ∂compoundPoissonMeasure r μ =
      r * ∫ x, ‖x‖ ^ 2 ∂μ + r ^ 2 * ‖∫ x, x ∂μ‖ ^ 2 :=
  integral_compoundPoissonMeasure_of_forall_integral_convolutionPower
    (memLp_id_compoundPoissonMeasure (by simp) hμ r).integrable_norm_pow'
    (μ.integral_norm_sq_convolutionPower hμ)

/-- The fourth moment of the norm under a compound Poisson law of rate `r` with centred jump law
`μ` is `r E‖X‖⁴ + r² ((E‖X‖²)² + 2 E⟪X, Y⟫²)`, with `X` and `Y` independent of law `μ`. -/
theorem integral_norm_pow_four_compoundPoissonMeasure_of_integral_eq_zero (hμ : MemLp id 4 μ)
    (hμ0 : ∫ x, x ∂μ = 0) (r : ℝ≥0) :
    ∫ x, ‖x‖ ^ 4 ∂compoundPoissonMeasure r μ = r * ∫ x, ‖x‖ ^ 4 ∂μ +
      r ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 + 2 * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ) :=
  integral_compoundPoissonMeasure_of_forall_integral_convolutionPower
    (memLp_id_compoundPoissonMeasure (by simp) hμ r).integrable_norm_pow'
    (μ.integral_norm_pow_four_convolutionPower_of_integral_eq_zero hμ hμ0)

end Rate

section Intensity

section Normed

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd₂ E] {ν : Measure E} [IsFiniteMeasure ν]

/-- If the finite jump intensity `ν` has a finite moment of order `p < ∞`, then so does its compound
Poisson law. -/
theorem memLp_id_compoundPoissonMeasure_cond {p : ℝ≥0∞} (hp : p ≠ ∞) (hν : MemLp id p ν) :
    MemLp id p (compoundPoissonMeasure (ν univ).toNNReal (cond ν univ)) := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  have hmass : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν0
  have := cond_isProbabilityMeasure hmass
  exact memLp_id_compoundPoissonMeasure hp (hν.cond univ) _

/-- The Bochner integral of `x` under the compound Poisson law with finite jump intensity `ν` is
`∫ x ∂ν`. This is an identity of Bochner integrals, with their conventional values: if `E` is not
complete, or if `ν` has no finite first moment, both sides are `0` by convention and say nothing
about a mean. If `E` is complete and `ν` has a finite first moment, then so does the law
(`memLp_id_compoundPoissonMeasure_cond` with `p = 1`), and the integral is its mean. -/
@[simp]
theorem integral_id_compoundPoissonMeasure_cond [NormedSpace ℝ E] :
    ∫ x, x ∂compoundPoissonMeasure (ν univ).toNNReal (cond ν univ) = ∫ x, x ∂ν := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE]
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  have hmass : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν0
  have := cond_isProbabilityMeasure hmass
  rw [integral_id_compoundPoissonMeasure, ← NNReal.smul_def,
    ν.toNNReal_smul_integral_cond_eq_setIntegral univ _ (measure_ne_top _ _), setIntegral_univ]

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ν : Measure E} [IsFiniteMeasure ν]

/-- The second moment of the norm under the compound Poisson law with finite jump intensity `ν` is
`∫ ‖x‖² ∂ν + ‖∫ x ∂ν‖²`. -/
theorem integral_norm_sq_compoundPoissonMeasure_cond (hν : MemLp id 2 ν) :
    ∫ x, ‖x‖ ^ 2 ∂compoundPoissonMeasure (ν univ).toNNReal (cond ν univ) =
      ∫ x, ‖x‖ ^ 2 ∂ν + ‖∫ x, x ∂ν‖ ^ 2 := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  have hmass : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν0
  have := cond_isProbabilityMeasure hmass
  have hsq := ν.toNNReal_smul_integral_cond_eq_setIntegral univ (‖·‖ ^ 2) (measure_ne_top _ _)
  have hmean := ν.toNNReal_smul_integral_cond_eq_setIntegral univ (fun x ↦ x) (measure_ne_top _ _)
  rw [setIntegral_univ, NNReal.smul_def] at hsq hmean
  rw [integral_norm_sq_compoundPoissonMeasure (hν.cond univ), ← hsq, ← hmean, norm_smul,
    Real.norm_of_nonneg NNReal.zero_le_coe, mul_pow, smul_eq_mul]

/-- The fourth moment of the norm under the compound Poisson law with centred finite jump
intensity `ν` is `∫ ‖x‖⁴ ∂ν + (∫ ‖x‖² ∂ν)² + 2 ∫∫ ⟪x, y⟫² ∂ν ∂ν`. -/
theorem integral_norm_pow_four_compoundPoissonMeasure_cond_of_integral_eq_zero
    (hν : MemLp id 4 ν) (hν0 : ∫ x, x ∂ν = 0) :
    ∫ x, ‖x‖ ^ 4 ∂compoundPoissonMeasure (ν univ).toNNReal (cond ν univ) =
      ∫ x, ‖x‖ ^ 4 ∂ν + (∫ x, ‖x‖ ^ 2 ∂ν) ^ 2 + 2 * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂ν ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hne
  · simp
  have hmass : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hne
  have := cond_isProbabilityMeasure hmass
  rw [integral_norm_pow_four_compoundPoissonMeasure_of_integral_eq_zero (hν.cond univ)
    (by rw [integral_cond_eq_setAverage, setAverage_eq, setIntegral_univ, hν0, smul_zero])]
  have hcond (f : E → ℝ) :=
    ν.toNNReal_smul_integral_cond_eq_setIntegral univ f (measure_ne_top _ _)
  simp only [setIntegral_univ, NNReal.smul_def] at hcond
  simp only [← hcond, smul_eq_mul, integral_const_mul]
  ring

end Intensity

end EpsilonEridani
