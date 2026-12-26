/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import EpsilonEridani.Mathematics.Probability.ConditionalProbabilityExtensions
import EpsilonEridani.Mathematics.Probability.Moments.ConvolutionPowerExtensions
import TauCeti.MeasureTheory.Integral.Bind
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

* `TauCeti.Probability.integral_norm_sq_compoundPoissonMeasure`,
  `TauCeti.Probability.integral_norm_pow_four_compoundPoissonMeasure_of_integral_eq_zero`: the
  moments in terms of the rate and the jump law.
* `TauCeti.Probability.memLp_id_compoundPoissonMeasure_cond`,
  `TauCeti.Probability.integral_id_compoundPoissonMeasure_cond`: the moments of order `p < ∞` are
  finite if those of the finite jump intensity are, and the mean is that of the intensity.
* `TauCeti.Probability.integral_norm_sq_compoundPoissonMeasure_cond`,
  `TauCeti.Probability.integral_norm_pow_four_compoundPoissonMeasure_cond_of_integral_eq_zero`:
  the moments in terms of the finite jump intensity.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

section Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {μ : Measure E} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- If the `k`-th moment of the norm under the `n`-th convolution power of the jump law is
`n a + n (n - 1) b`, then under the compound Poisson law of rate `r` it is `r a + r² b`: the mean
number of jumps is `r`, and the mean number of ordered pairs of distinct jumps is `r²`. -/
private lemma integral_norm_pow_compoundPoissonMeasure_of_forall_convolutionPower {k : ℕ}
    (hμ : MemLp id k μ) (r : ℝ≥0) {a b : ℝ}
    (h : ∀ n : ℕ, ∫ x, ‖x‖ ^ k ∂μ.convolutionPower n = n * a + n * (n - 1) * b) :
    ∫ x, ‖x‖ ^ k ∂compoundPoissonMeasure r μ = r * a + r ^ 2 * b := by
  have hint := (memLp_id_compoundPoissonMeasure (by simp) hμ r).integrable_norm_pow'
  have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using integrable_natCast_rpow_poissonMeasure r 1
  have h2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
    simpa using integrable_natCast_rpow_poissonMeasure r 2
  have hsq := integral_sq_map_cast_poissonMeasure r
  rw [integral_map (by fun_prop) (by fun_prop)] at hsq
  rw [compoundPoissonMeasure_def] at hint ⊢
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable (by simpa only [id_eq] using hint)]
  have hpoly (n : ℕ) : (n : ℝ) * a + n * (n - 1) * b = n * (a - b) + n ^ 2 * b := by ring
  simp_rw [h, hpoly]
  rw [integral_add (h1.mul_const _) (h2.mul_const _), integral_mul_const, integral_mul_const,
    integral_natCast_poissonMeasure, hsq]
  ring

/-- The second moment of the norm under a compound Poisson law of rate `r` with jump law `μ` is
`r E‖X‖² + r² ‖E X‖²`. -/
theorem integral_norm_sq_compoundPoissonMeasure (hμ : MemLp id 2 μ) (r : ℝ≥0) :
    ∫ x, ‖x‖ ^ 2 ∂compoundPoissonMeasure r μ =
      r * ∫ x, ‖x‖ ^ 2 ∂μ + r ^ 2 * ‖∫ x, x ∂μ‖ ^ 2 :=
  integral_norm_pow_compoundPoissonMeasure_of_forall_convolutionPower (by exact_mod_cast hμ) r
    (μ.integral_norm_sq_convolutionPower hμ)

/-- The fourth moment of the norm under a compound Poisson law of rate `r` with centred jump law
`μ` is `r E‖X‖⁴ + r² ((E‖X‖²)² + 2 E⟪X, Y⟫²)`, with `X` and `Y` independent of law `μ`. -/
theorem integral_norm_pow_four_compoundPoissonMeasure_of_integral_eq_zero (hμ : MemLp id 4 μ)
    (hμ0 : ∫ x, x ∂μ = 0) (r : ℝ≥0) :
    ∫ x, ‖x‖ ^ 4 ∂compoundPoissonMeasure r μ = r * ∫ x, ‖x‖ ^ 4 ∂μ +
      r ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 + 2 * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ) :=
  integral_norm_pow_compoundPoissonMeasure_of_forall_convolutionPower (by exact_mod_cast hμ) r
    (μ.integral_norm_pow_four_convolutionPower_of_integral_eq_zero hμ hμ0)

end Rate

section Intensity

/-- The total mass of a finite measure times an integral against its normalisation is the integral
against the measure itself. -/
private lemma toNNReal_smul_integral_cond_univ {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (ν : Measure α) [IsFiniteMeasure ν] (f : α → G) :
    ((ν univ).toNNReal : ℝ) • ∫ x, f x ∂cond ν univ = ∫ x, f x ∂ν := by
  rw [← NNReal.smul_def, ν.toNNReal_smul_integral_cond_eq_setIntegral univ f (measure_ne_top _ _),
    setIntegral_univ]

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

/-- The integral of `x` under the compound Poisson law with finite jump intensity `ν` is `∫ x ∂ν`.
If `ν` has a finite first moment, then so does the law
(`memLp_id_compoundPoissonMeasure_cond` with `p = 1`), and this is its mean. The space `E` is
assumed complete because every Bochner integral in an incomplete space is `0` by convention, and
would not be the mean. No integrability is assumed: if `ν` has no finite first moment, both sides
are `0` by the convention for non-integrable functions, and the law has no mean. -/
@[simp]
theorem integral_id_compoundPoissonMeasure_cond [NormedSpace ℝ E] [CompleteSpace E] :
    ∫ x, x ∂compoundPoissonMeasure (ν univ).toNNReal (cond ν univ) = ∫ x, x ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  have hmass : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν0
  have := cond_isProbabilityMeasure hmass
  rw [integral_id_compoundPoissonMeasure, toNNReal_smul_integral_cond_univ]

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
  rw [integral_norm_sq_compoundPoissonMeasure (hν.cond univ),
    ← toNNReal_smul_integral_cond_univ ν (‖·‖ ^ 2), ← toNNReal_smul_integral_cond_univ ν fun x ↦ x,
    norm_smul, Real.norm_of_nonneg NNReal.zero_le_coe, mul_pow, smul_eq_mul]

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
  simp only [← toNNReal_smul_integral_cond_univ ν, smul_eq_mul, integral_const_mul]
  ring

end Intensity

end TauCeti.Probability
