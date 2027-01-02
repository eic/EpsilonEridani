/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Measure.WithDensity.Normalization
public import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
public import EpsilonEridani.Mathematics.Probability.MonteCarloAverage
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Importance sampling and the weighted Monte Carlo estimator

To integrate a signed density `f` against a measure `μ`, importance sampling draws points from
a *proposal* law `μ.withDensity g`, with `g` a density against `μ`, and gives each point `x` the
*weight* `f x / g x` (`ImportanceSampling.weight f g`). The weight is real-valued and may be
negative, as the weights of an event generator with negative-weight events are.

The standing hypotheses are the ones an implementation needs: `g` is almost everywhere measurable
and almost everywhere finite, and `g` vanishes only where `f` does
(`∀ᵐ x ∂μ, g x = 0 → f x = 0`), so that every region where `f` has mass is ever proposed.
Under them:

* `integral_weight`: the integral of the weight against the proposal law is `∫ f dμ`, so for a
  normalised proposal the mean weight is an unbiased estimator of the integral. An observable `O`
  is estimated with the weight of `f * O`, which is `weight f g * O` (`weight_mul`), and its
  integral against the proposal law is `∫ f O dμ` (`integral_weight_mul`). The `_mul`
  results need `g` to vanish only where `f O` does.
* `withDensityᵥ_weight`: the proposal law reweighted by `weight f g` is the signed measure with
  density `f`. This is the statement that a weighted sample is a sample of `f`.

The variance results additionally assume a normalised proposal (`∫⁻ g dμ = 1`, which also makes
`g` almost everywhere finite), the support condition above, and a square-integrable weight
(`MemLp (weight f g) 2`; otherwise Mathlib's `variance` is `0`):

* `variance_weight`: the variance of the weight is `∫ f² / g dμ - (∫ f dμ)²`.
* `sq_integral_abs_sub_sq_integral_le_variance_weight` and
  `variance_weight_optimalProposal`: that variance is at least `(∫ |f| dμ)² - (∫ f dμ)²` for
  every such proposal, and the proposal `|f| / ∫ |f| dμ` (`optimalProposal`) attains the bound.
  The optimal proposal gives every point the weight `(∫ |f| dμ) · sign (f x)`
  (`weight_optimalProposal`), so for a non-negative `f` it has zero variance
  (`variance_weight_optimalProposal_eq_zero_of_nonneg`).
* `variance_weight_optimalProposal_le_variance_weight`: hence the optimal proposal minimises the
  variance over all such proposals.
* `variance_weight_mul`, `sq_integral_abs_sub_sq_integral_le_variance_weight_mul`,
  `variance_weight_mul_optimalProposal` and
  `variance_weight_mul_optimalProposal_le_variance_weight_mul`: the same for an observable `O`,
  whose weighted value `weight f g * O` has variance `∫ (f O)² / g dμ - (∫ f O dμ)²`, at least
  `(∫ |f O| dμ)² - (∫ f O dμ)²`, with equality for the proposal `|f O| / ∫ |f O| dμ`, which has
  zero variance when `f O ≥ 0` (`variance_weight_mul_optimalProposal_eq_zero_of_nonneg`).

Without normalisation or integrability, the extended second moment
`weightSecondMoment f g ν = ∫⁻ w² dν` of the weight compares two proposals:

* `two_mul_weightSecondMoment_le`: for proposals `g` and `h`, with `h` vanishing only where `f`
  does, twice the second moment of `g`'s weight is at most the second moment of `h`'s weight plus
  the second moment of `g`'s weight under `h`'s law. It drives the optimality of channel weights in
  `EpsilonEridani.Mathematics.Probability.MultiChannel`.
* `weightSecondMoment_le_of_le`: hence, if the second moment of `g`'s weight is finite and not
  exceeded by its second moment under `h`'s law, it is at most the second moment of `h`'s weight.
* `weightSecondMoment_withDensity`: under the proposal law the second moment of the weight is
  `∫⁻ f² / g dμ`.
* `weightSecondMoment_eq_eLpNorm_sq`: under any measure for which the weight is almost everywhere
  strongly measurable, the extended second moment is the square of the `L²` seminorm of the weight.
* `memLp_weight_two_iff_weightSecondMoment_ne_top`: hence the weight is square-integrable exactly
  when its second moment under the proposal law is finite.

For a normalised proposal vanishing only where `f` does and a square-integrable weight,
`variance_weight_eq_toReal_weightSecondMoment_sub` gives the variance as that second moment minus
`(∫ f dμ)²`, so for two such proposals the smaller second moment has the smaller variance
(`variance_weight_le_of_weightSecondMoment_le`).

For an integrable target density `f` and the estimator built from draws `X i`:

* `integral_inv_mul_sum_weight`: for any draws with the proposal law, independent or not, the
  average `(1/n) ∑_{i < n} weight f g (X i)` has integral `∫ f dμ` against `P` for every
  `n ≥ 1`, its expectation when `P` is a probability measure.
* `ae_tendsto_inv_mul_sum_weight`: for pairwise independent draws with the proposal law, that
  average converges to `∫ f dμ` almost surely, by Mathlib's strong law of large numbers. This is
  the convergence of the cross-section estimator of an event generator.

Both are instances of `EpsilonEridani.MonteCarlo.integral_inv_smul_sum` and
`EpsilonEridani.MonteCarlo.ae_tendsto_inv_smul_sum`, the same statements for an arbitrary
integrable observable of draws with an arbitrary law.

## References

* G. P. Lepage, *A new algorithm for adaptive multidimensional integration*,
  J. Comput. Phys. 27 (1978) 192.
* A. B. Owen, *Monte Carlo theory, methods and examples* (2013), Chapter 9, for the variance of
  the importance-sampling estimator and its optimal proposal.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped ENNReal Topology

namespace EpsilonEridani.ImportanceSampling

variable {α : Type*} {f : α → ℝ} {g : α → ℝ≥0∞}

/-- The importance weight `f x / g x` of a point `x` drawn from the proposal law
`μ.withDensity g`, for the signed target density `f` against `μ`. It is `0` where `g x` is `0`
or `∞`. -/
def weight (f : α → ℝ) (g : α → ℝ≥0∞) (x : α) : ℝ := f x / (g x).toReal

/-- Unfolds `weight`; the body of `weight` is not exposed outside this module. -/
theorem weight_apply (f : α → ℝ) (g : α → ℝ≥0∞) (x : α) : weight f g x = f x / (g x).toReal :=
  (rfl)

/-- The weight vanishes where the proposal density vanishes. -/
@[simp]
theorem weight_of_eq_zero {x : α} (h : g x = 0) : weight f g x = 0 := by
  simp [weight_apply, h]

/-- The weight vanishes where the proposal density is infinite. -/
@[simp]
theorem weight_of_eq_top {x : α} (h : g x = ∞) : weight f g x = 0 := by
  simp [weight_apply, h]

/-- The weight for the integrand `f * O` is the weight for `f` times the observable `O`. -/
@[simp]
theorem weight_mul_apply (f O : α → ℝ) (g : α → ℝ≥0∞) (x : α) :
    weight (f * O) g x = weight f g x * O x := by
  simp only [weight_apply, Pi.mul_apply, mul_div_right_comm]

/-- The weight for the integrand `f * O` is the weight for `f` times the observable `O`, as
functions. -/
@[simp]
theorem weight_mul (f O : α → ℝ) (g : α → ℝ≥0∞) : weight (f * O) g = weight f g * O :=
  funext (weight_mul_apply f O g)

/-- The weight for `|f|` is the absolute value of the weight for `f`. -/
@[simp]
theorem weight_abs_apply (f : α → ℝ) (g : α → ℝ≥0∞) (x : α) :
    weight |f| g x = |weight f g x| := by
  simp only [weight_apply, Pi.abs_apply, abs_div, ENNReal.abs_toReal]

/-- The weight for `|f|` is the absolute value of the weight for `f`, as functions. -/
@[simp]
theorem weight_abs (f : α → ℝ) (g : α → ℝ≥0∞) : weight |f| g = |weight f g| :=
  funext (weight_abs_apply f g)

/-- Away from the points where `g` is infinite, or zero while `f` is not, the density times the
weight recovers the target. -/
theorem toReal_mul_weight {x : α} (hx : g x ≠ ∞) (hfg : g x = 0 → f x = 0) :
    (g x).toReal * weight f g x = f x := by
  rcases eq_or_ne (g x) 0 with h | h
  · simp [h, hfg h]
  · rw [weight_apply, mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.2 ⟨h, hx⟩)]

/-- The density times the squared weight is `f² / g`, with no support or finiteness condition. -/
theorem toReal_mul_weight_sq (f : α → ℝ) (g : α → ℝ≥0∞) (x : α) :
    (g x).toReal * weight f g x ^ 2 = f x ^ 2 / (g x).toReal := by
  rcases eq_or_ne (g x).toReal 0 with h | h
  · simp [weight_apply, h]
  · rw [weight_apply]
    field_simp

/-- **Comparison of two proposals, pointwise.** For proposal densities `g` and `h`, with `h`
finite at `x` and vanishing there only if `f` does, `2 g w_g² ≤ h (w_h² + w_g²)`, where `w_g` and
`w_h` are the two importance weights at `x` and densities are read in `ℝ` through `toReal`. Where
`g x` is finite the gap is `h (w_h - w_g)²`; where it is infinite the left-hand side is `0`. -/
theorem two_mul_toReal_mul_weight_sq_le {h : α → ℝ≥0∞} {x : α} (hh : h x ≠ ∞)
    (hfh : h x = 0 → f x = 0) :
    2 * ((g x).toReal * weight f g x ^ 2) ≤
      (h x).toReal * (weight f h x ^ 2 + weight f g x ^ 2) := by
  rcases eq_or_ne (g x) ∞ with hg | hg
  · rw [hg, ENNReal.toReal_top, zero_mul, mul_zero]
    positivity
  -- `g w_g² = f w_g = h w_h w_g`, which is at most `h (w_h² + w_g²) / 2`.
  have hgw : (g x).toReal * weight f g x ^ 2 = (h x).toReal * weight f h x * weight f g x := by
    rw [toReal_mul_weight hh hfh]
    rcases eq_or_ne (g x) 0 with h0 | h0
    · simp [weight_of_eq_zero h0]
    · rw [sq, ← mul_assoc, toReal_mul_weight hg fun h' => absurd h' h0]
  rw [hgw]
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := h x))
    (sq_nonneg (weight f h x - weight f g x))]

/-- **Comparison of two proposals, pointwise, in `ℝ≥0∞`.** For proposal densities `g` and `h`,
with `h` vanishing at `x` only if `f` does, `2 g w_g² ≤ h w_h² + h w_g²`, where `w_g` and `w_h`
are the two importance weights at `x`. No finiteness is needed: where `g x = ∞` the weight `w_g`
vanishes, and where `h x = ∞` the right-hand side is infinite unless `w_g` vanishes. -/
theorem two_mul_mul_ofReal_weight_sq_le {h : α → ℝ≥0∞} {x : α} (hfh : h x = 0 → f x = 0) :
    2 * (g x * ENNReal.ofReal (weight f g x ^ 2)) ≤
      h x * ENNReal.ofReal (weight f h x ^ 2) + h x * ENNReal.ofReal (weight f g x ^ 2) := by
  rcases eq_or_ne (g x) ∞ with hg | hg
  · simp [weight_of_eq_top hg]
  rcases eq_or_ne (weight f g x) 0 with hw | hw
  · simp [hw]
  rcases eq_or_ne (h x) ∞ with hh | hh
  · simp [hh, hw]
  calc 2 * (g x * ENNReal.ofReal (weight f g x ^ 2))
      = ENNReal.ofReal (2 * ((g x).toReal * weight f g x ^ 2)) := by
        simp [ENNReal.ofReal_mul, hg]
    _ ≤ ENNReal.ofReal ((h x).toReal * (weight f h x ^ 2 + weight f g x ^ 2)) :=
        ENNReal.ofReal_le_ofReal (two_mul_toReal_mul_weight_sq_le hh hfh)
    _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hh,
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), mul_add]

variable [MeasurableSpace α] {μ : Measure α}

/-- The weight of almost everywhere measurable `f` and `g` is almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_weight (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (weight f g) μ :=
  hf.div hg.ennreal_toReal

/-- The weight is almost everywhere strongly measurable under the proposal law. -/
@[fun_prop]
theorem aestronglyMeasurable_weight (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEStronglyMeasurable (weight f g) (μ.withDensity g) :=
  (aemeasurable_weight hf hg).aestronglyMeasurable.mono_ac
    (withDensity_absolutelyContinuous μ g)

/-- Almost everywhere, the density times the weight recovers the target. -/
theorem toReal_smul_weight_ae_eq (hg_top : ∀ᵐ x ∂μ, g x < ∞)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) :
    (fun x => (g x).toReal • weight f g x) =ᵐ[μ] f := by
  filter_upwards [hg_top, hfg] with x hx hx0
  rw [smul_eq_mul, toReal_mul_weight hx.ne hx0]

/-- **Unbiasedness of importance sampling.** The integral of the weight against the proposal law
is the integral of the target density. For a normalised proposal (`∫⁻ g dμ = 1`) this says the
expected weight is `∫ f dμ`. -/
theorem integral_weight (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) :
    ∫ x, weight f g x ∂μ.withDensity g = ∫ x, f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hg hg_top]
  exact integral_congr_ae (toReal_smul_weight_ae_eq hg_top hfg)

/-- **Importance-sampled observables.** The integral of `weight f g * O` against the proposal law
is `∫ f O dμ`, its expectation when the proposal is normalised. -/
theorem integral_weight_mul (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞)
    {O : α → ℝ} (hfg : ∀ᵐ x ∂μ, g x = 0 → f x * O x = 0) :
    ∫ x, weight f g x * O x ∂μ.withDensity g = ∫ x, f x * O x ∂μ := by
  simp_rw [← weight_mul_apply]
  exact integral_weight hg hg_top (by simpa only [Pi.mul_apply] using hfg)

/-- The weight is integrable under the proposal law exactly when the target density is
integrable. -/
theorem integrable_weight_iff (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) :
    Integrable (weight f g) (μ.withDensity g) ↔ Integrable f μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hg hg_top]
  exact integrable_congr (toReal_smul_weight_ae_eq hg_top hfg)

/-- The weighted value `weight f g * O` of an observable is integrable under the proposal law
exactly when `f O` is integrable. -/
theorem integrable_weight_mul_iff (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞)
    {O : α → ℝ} (hfg : ∀ᵐ x ∂μ, g x = 0 → f x * O x = 0) :
    Integrable (weight f g * O) (μ.withDensity g) ↔ Integrable (f * O) μ := by
  rw [← weight_mul]
  exact integrable_weight_iff hg hg_top (by simpa only [Pi.mul_apply] using hfg)

/-- **The weighted sample is a sample of the target.** The proposal law reweighted by the
importance weight is the signed measure with density `f`. -/
theorem withDensityᵥ_weight (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) :
    (μ.withDensity g).withDensityᵥ (weight f g) = μ.withDensityᵥ f := by
  by_cases hf : Integrable f μ
  · have hfg' := toReal_smul_weight_ae_eq hg_top hfg
    rw [← withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hg hg_top
      ((integrable_congr hfg').2 hf)]
    exact WithDensityᵥEq.congr_ae hfg'
  · rw [withDensityᵥ_eq_zero_of_not_integrable hf, withDensityᵥ_eq_zero_of_not_integrable
      (mt (integrable_weight_iff hg hg_top hfg).1 hf)]

/-- The second moment of the weight under the proposal law is `∫ f² / g dμ`. -/
theorem integral_weight_sq (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞) :
    ∫ x, weight f g x ^ 2 ∂μ.withDensity g = ∫ x, f x ^ 2 / (g x).toReal ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hg hg_top]
  simp only [smul_eq_mul, toReal_mul_weight_sq]

/-- The weight is square-integrable under the proposal law exactly when `f² / g` is integrable
against `μ`. -/
theorem memLp_weight_two_iff (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hg_top : ∀ᵐ x ∂μ, g x < ∞) :
    MemLp (weight f g) 2 (μ.withDensity g) ↔ Integrable (fun x => f x ^ 2 / (g x).toReal) μ := by
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_weight hf hg),
    integrable_withDensity_iff_integrable_smul₀' hg hg_top]
  simp only [smul_eq_mul, toReal_mul_weight_sq]

/-- The weighted value `weight f g * O` of an observable is square-integrable under the proposal
law exactly when `(f O)² / g` is integrable against `μ`. -/
theorem memLp_weight_mul_two_iff {O : α → ℝ} (hf : AEMeasurable (f * O) μ) (hg : AEMeasurable g μ)
    (hg_top : ∀ᵐ x ∂μ, g x < ∞) :
    MemLp (weight f g * O) 2 (μ.withDensity g) ↔
      Integrable (fun x => (f x * O x) ^ 2 / (g x).toReal) μ := by
  rw [← weight_mul]
  simpa only [Pi.mul_apply] using memLp_weight_two_iff hf hg hg_top

/-- The *extended second moment* `∫⁻ w² dν` of the importance weight `w = weight f g` under a
measure `ν`. Under the proposal law `ν = μ.withDensity g` it is the second moment of the weight,
finite exactly when the weight is square-integrable
(`memLp_weight_two_iff_weightSecondMoment_ne_top`). -/
def weightSecondMoment (f : α → ℝ) (g : α → ℝ≥0∞) (ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (weight f g x ^ 2) ∂ν

/-- Unfolds `weightSecondMoment`; the body of `weightSecondMoment` is not exposed outside this
module. -/
theorem weightSecondMoment_def (f : α → ℝ) (g : α → ℝ≥0∞) (ν : Measure α) :
    weightSecondMoment f g ν = ∫⁻ x, ENNReal.ofReal (weight f g x ^ 2) ∂ν :=
  (rfl)

/-- The extended second moment is additive in the measure over finite sums. -/
@[simp]
theorem weightSecondMoment_finsetSum_measure {ι : Type*} (s : Finset ι) (ν : ι → Measure α) :
    weightSecondMoment f g (∑ i ∈ s, ν i) = ∑ i ∈ s, weightSecondMoment f g (ν i) := by
  simp [weightSecondMoment_def]

/-- The extended second moment is additive in the measure. -/
@[simp]
theorem weightSecondMoment_add_measure (ν₁ ν₂ : Measure α) :
    weightSecondMoment f g (ν₁ + ν₂) = weightSecondMoment f g ν₁ + weightSecondMoment f g ν₂ := by
  simp [weightSecondMoment_def]

/-- The extended second moment against the zero measure vanishes. -/
@[simp]
theorem weightSecondMoment_zero_measure : weightSecondMoment f g (0 : Measure α) = 0 := by
  simp [weightSecondMoment_def]

/-- The extended second moment is homogeneous in the measure. -/
@[simp]
theorem weightSecondMoment_smul_measure (c : ℝ≥0∞) (ν : Measure α) :
    weightSecondMoment f g (c • ν) = c * weightSecondMoment f g ν := by
  simp [weightSecondMoment_def]

/-- **The second moment under the proposal law.** For an almost everywhere finite proposal density
`g`, the extended second moment of the weight under its own law is `∫⁻ f² / g dμ`. -/
theorem weightSecondMoment_withDensity (hg : AEMeasurable g μ) (hg_top : ∀ᵐ x ∂μ, g x < ∞) :
    weightSecondMoment f g (μ.withDensity g) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2 / (g x).toReal) ∂μ := by
  rw [weightSecondMoment_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hg hg_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hg_top] with x hx
  rw [Pi.mul_apply, ← toReal_mul_weight_sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx.ne]

/-- **The second moment as an `L²` seminorm.** Under any measure `ν` for which the weight is
almost everywhere strongly measurable, its extended second moment is `‖w‖₂²`, the square of
`eLpNorm (weight f g) 2 ν`. -/
theorem weightSecondMoment_eq_eLpNorm_sq {ν : Measure α}
    (hw : AEStronglyMeasurable (weight f g) ν) :
    weightSecondMoment f g ν = eLpNorm (weight f g) 2 ν ^ 2 := by
  rw [TauCeti.eLpNorm_two_sq_eq_lintegral hw, weightSecondMoment_def]
  congr! 2 with x
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The weight is square-integrable under the proposal law exactly when its extended second moment
`weightSecondMoment f g (μ.withDensity g)` is finite. -/
theorem memLp_weight_two_iff_weightSecondMoment_ne_top (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    MemLp (weight f g) 2 (μ.withDensity g) ↔ weightSecondMoment f g (μ.withDensity g) ≠ ∞ := by
  rw [weightSecondMoment_eq_eLpNorm_sq (aestronglyMeasurable_weight hf hg),
    memLp_iff_eLpNorm_of_ne_zero two_ne_zero, lt_top_iff_ne_top, ENNReal.pow_ne_top_iff]
  simp

/-- **The extended second moment and the variance.** For a normalised proposal density `g` that
vanishes only where `f` does and whose weight is square-integrable, the variance of the weight is
its extended second moment `weightSecondMoment f g (μ.withDensity g)`, as a real number, minus
`(∫ f dμ)²`. -/
theorem variance_weight_eq_toReal_weightSecondMoment_sub (hg : AEMeasurable g μ)
    (hg1 : ∫⁻ x, g x ∂μ = 1) (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0)
    (hw : MemLp (weight f g) 2 (μ.withDensity g)) :
    variance (weight f g) (μ.withDensity g) =
      (weightSecondMoment f g (μ.withDensity g)).toReal - (∫ x, f x ∂μ) ^ 2 := by
  have := isProbabilityMeasure_withDensity_iff.2 hg1
  have hg_top : ∀ᵐ x ∂μ, g x < ∞ := ae_lt_top' hg (by simp [hg1])
  rw [variance_eq_sub hw, integral_weight hg hg_top hfg, Pi.pow_def, weightSecondMoment_def,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      (hw.aestronglyMeasurable.pow 2)]

/-- **Comparison of two proposals.** For proposal densities `g` and `h`, with `h` vanishing only
where `f` does, twice the extended second moment of `g`'s weight under its own law is at most the
second moment of `h`'s weight under `h`'s law plus the second moment of `g`'s weight under `h`'s
law. Hence `g`'s weight has the smaller second moment whenever its second moment under `h`'s law
does not exceed the one under its own and is finite (`weightSecondMoment_le_of_le`). -/
theorem two_mul_weightSecondMoment_le {h : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) (hfh : ∀ᵐ x ∂μ, h x = 0 → f x = 0) :
    2 * weightSecondMoment f g (μ.withDensity g) ≤
      weightSecondMoment f h (μ.withDensity h) + weightSecondMoment f g (μ.withDensity h) := by
  have hmg : AEMeasurable (fun x => ENNReal.ofReal (weight f g x ^ 2)) μ := by fun_prop
  have hmh : AEMeasurable (fun x => ENNReal.ofReal (weight f h x ^ 2)) μ := by fun_prop
  simp only [weightSecondMoment_def, lintegral_withDensity_eq_lintegral_mul₀ hg hmg,
    lintegral_withDensity_eq_lintegral_mul₀ hh hmg,
    lintegral_withDensity_eq_lintegral_mul₀ hh hmh, Pi.mul_apply]
  have hhmh : AEMeasurable (fun x => h x * ENNReal.ofReal (weight f h x ^ 2)) μ := by fun_prop
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left' hhmh]
  refine lintegral_mono_ae ?_
  filter_upwards [hfh] with x hfhx using two_mul_mul_ofReal_weight_sq_le hfhx

/-- **Comparing second moments through a cross moment.** If the extended second moment of `g`'s
weight is finite and its second moment under `h`'s law does not exceed it, then `g`'s weight has
a second moment at most that of `h`'s weight, for any proposal `h` vanishing only where `f` does.
-/
theorem weightSecondMoment_le_of_le {h : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) (hfh : ∀ᵐ x ∂μ, h x = 0 → f x = 0)
    (hle : weightSecondMoment f g (μ.withDensity h) ≤ weightSecondMoment f g (μ.withDensity g))
    (hM : weightSecondMoment f g (μ.withDensity g) ≠ ∞) :
    weightSecondMoment f g (μ.withDensity g) ≤ weightSecondMoment f h (μ.withDensity h) := by
  refine ENNReal.le_of_add_le_add_right hM ?_
  calc _ = 2 * weightSecondMoment f g (μ.withDensity g) := (two_mul _).symm
    _ ≤ _ := two_mul_weightSecondMoment_le hf hg hh hfh
    _ ≤ _ := by gcongr

/-- **Comparing variances through second moments.** For normalised proposal densities `g` and `h`
that vanish only where `f` does, with `h`'s weight square-integrable, if the extended second moment
of `g`'s weight is at most that of `h`'s weight, then so is its variance. -/
theorem variance_weight_le_of_weightSecondMoment_le {h : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) (hg1 : ∫⁻ x, g x ∂μ = 1)
    (hh1 : ∫⁻ x, h x ∂μ = 1) (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0)
    (hfh : ∀ᵐ x ∂μ, h x = 0 → f x = 0)
    (hle : weightSecondMoment f g (μ.withDensity g) ≤ weightSecondMoment f h (μ.withDensity h))
    (hwh : MemLp (weight f h) 2 (μ.withDensity h)) :
    variance (weight f g) (μ.withDensity g) ≤ variance (weight f h) (μ.withDensity h) := by
  have hMh := (memLp_weight_two_iff_weightSecondMoment_ne_top hf hh).1 hwh
  have hwg := (memLp_weight_two_iff_weightSecondMoment_ne_top hf hg).2 (ne_top_of_le_ne_top hMh hle)
  rw [variance_weight_eq_toReal_weightSecondMoment_sub hg hg1 hfg hwg,
    variance_weight_eq_toReal_weightSecondMoment_sub hh hh1 hfh hwh]
  exact sub_le_sub_right (ENNReal.toReal_mono hMh hle) _

/-- **The variance of the importance weight.** For a normalised proposal density `g` that vanishes
only where `f` does and whose weight is square-integrable, the variance of the weight is
`∫ f² / g dμ - (∫ f dμ)²`. -/
theorem variance_weight (hg : AEMeasurable g μ) (hg1 : ∫⁻ x, g x ∂μ = 1)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) (hw : MemLp (weight f g) 2 (μ.withDensity g)) :
    variance (weight f g) (μ.withDensity g) =
      ∫ x, f x ^ 2 / (g x).toReal ∂μ - (∫ x, f x ∂μ) ^ 2 := by
  have := isProbabilityMeasure_withDensity_iff.2 hg1
  have hg_top : ∀ᵐ x ∂μ, g x < ∞ := ae_lt_top' hg (by simp [hg1])
  rw [variance_eq_sub hw]
  simp only [Pi.pow_apply]
  rw [integral_weight_sq hg hg_top, integral_weight hg hg_top hfg]

/-- **The variance of an importance-sampled observable.** For a normalised proposal density `g`
that vanishes only where `f O` does, and an observable `O` whose weighted value is
square-integrable, the variance of `weight f g * O` is `∫ (f O)² / g dμ - (∫ f O dμ)²`. -/
theorem variance_weight_mul (hg : AEMeasurable g μ) (hg1 : ∫⁻ x, g x ∂μ = 1) {O : α → ℝ}
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x * O x = 0)
    (hw : MemLp (weight f g * O) 2 (μ.withDensity g)) :
    variance (weight f g * O) (μ.withDensity g) =
      ∫ x, (f x * O x) ^ 2 / (g x).toReal ∂μ - (∫ x, f x * O x ∂μ) ^ 2 := by
  rw [← weight_mul] at hw ⊢
  exact variance_weight hg hg1 (by simpa only [Pi.mul_apply] using hfg) hw

/-- **No proposal beats `|f|`.** For every normalised proposal density that vanishes only where `f`
does and whose weight is square-integrable, the variance of the importance weight is at least
`(∫ |f| dμ)² - (∫ f dμ)²`. -/
theorem sq_integral_abs_sub_sq_integral_le_variance_weight (hg : AEMeasurable g μ)
    (hg1 : ∫⁻ x, g x ∂μ = 1) (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0)
    (hw : MemLp (weight f g) 2 (μ.withDensity g)) :
    (∫ x, |f x| ∂μ) ^ 2 - (∫ x, f x ∂μ) ^ 2 ≤ variance (weight f g) (μ.withDensity g) := by
  -- The weight of `|f|` is `|weight f g|`. Its variance, `∫ f² / g dμ - (∫ |f| dμ)²` by
  -- `variance_weight`, is non-negative.
  have h := variance_nonneg (weight |f| g) (μ.withDensity g)
  rw [variance_weight hg hg1 (by filter_upwards [hfg] with x hx h0 using by simp [hx h0])
    (weight_abs f g ▸ hw.abs)] at h
  rw [variance_weight hg hg1 hfg hw]
  simp only [Pi.abs_apply, sq_abs] at h
  linarith

/-- **No proposal beats `|f O|` for an observable.** For every normalised proposal density that
vanishes only where `f O` does, and an observable `O` whose weighted value is square-integrable, the
variance of `weight f g * O` is at least `(∫ |f O| dμ)² - (∫ f O dμ)²`. -/
theorem sq_integral_abs_sub_sq_integral_le_variance_weight_mul (hg : AEMeasurable g μ)
    (hg1 : ∫⁻ x, g x ∂μ = 1) {O : α → ℝ} (hfg : ∀ᵐ x ∂μ, g x = 0 → f x * O x = 0)
    (hw : MemLp (weight f g * O) 2 (μ.withDensity g)) :
    (∫ x, |f x * O x| ∂μ) ^ 2 - (∫ x, f x * O x ∂μ) ^ 2 ≤
      variance (weight f g * O) (μ.withDensity g) := by
  rw [← weight_mul] at hw ⊢
  exact sq_integral_abs_sub_sq_integral_le_variance_weight hg hg1
    (by simpa only [Pi.mul_apply] using hfg) hw

/-- The variance-minimising proposal density `|f| / ∫ |f| dμ`. It is `0` when `∫ |f| dμ = 0`, in
particular when `|f|` is not integrable; the optimality results assume `Integrable f μ` and
`∫ |f| dμ ≠ 0`. -/
def optimalProposal (f : α → ℝ) (μ : Measure α) (x : α) : ℝ≥0∞ :=
  ENNReal.ofReal (|f x| / ∫ y, |f y| ∂μ)

/-- Unfolds `optimalProposal`; its body is not exposed outside this module. -/
theorem optimalProposal_apply (f : α → ℝ) (μ : Measure α) (x : α) :
    optimalProposal f μ x = ENNReal.ofReal (|f x| / ∫ y, |f y| ∂μ) :=
  (rfl)

/-- The real value of the optimal proposal density is `|f| / ∫ |f| dμ`. -/
@[simp]
theorem toReal_optimalProposal (f : α → ℝ) (μ : Measure α) (x : α) :
    (optimalProposal f μ x).toReal = |f x| / ∫ y, |f y| ∂μ :=
  ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))

/-- The optimal proposal density is finite everywhere. -/
@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem optimalProposal_ne_top (f : α → ℝ) (μ : Measure α) (x : α) : optimalProposal f μ x ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- The optimal proposal density is finite everywhere. -/
@[simp]
theorem optimalProposal_lt_top (f : α → ℝ) (μ : Measure α) (x : α) : optimalProposal f μ x < ∞ :=
  ENNReal.ofReal_lt_top

/-- The optimal proposal density is almost everywhere measurable when `f` is. -/
@[fun_prop]
theorem aemeasurable_optimalProposal (hf : AEMeasurable f μ) :
    AEMeasurable (optimalProposal f μ) μ :=
  (hf.abs.div_const _).ennreal_ofReal

/-- The optimal proposal is a probability density. -/
theorem lintegral_optimalProposal_eq_one (hf : Integrable f μ) (hf0 : ∫ x, |f x| ∂μ ≠ 0) :
    ∫⁻ x, optimalProposal f μ x ∂μ = 1 := by
  simp only [optimalProposal_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.abs.div_const _)
    (ae_of_all _ fun _ => div_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)),
    integral_div, div_self hf0, ENNReal.ofReal_one]

/-- The optimal proposal law is a probability measure. -/
theorem isProbabilityMeasure_withDensity_optimalProposal (hf : Integrable f μ)
    (hf0 : ∫ x, |f x| ∂μ ≠ 0) : IsProbabilityMeasure (μ.withDensity (optimalProposal f μ)) :=
  isProbabilityMeasure_withDensity_iff.2 (lintegral_optimalProposal_eq_one hf hf0)

/-- The optimal proposal vanishes exactly where `f` does. -/
theorem optimalProposal_eq_zero_iff (hf0 : ∫ x, |f x| ∂μ ≠ 0) {x : α} :
    optimalProposal f μ x = 0 ↔ f x = 0 := by
  rw [optimalProposal_apply, ENNReal.ofReal_eq_zero,
    div_le_iff₀ ((integral_nonneg fun _ => abs_nonneg _).lt_of_ne' hf0), zero_mul,
    abs_nonpos_iff]

/-- **The optimal proposal fixes the weight magnitude.** Against the optimal proposal the weight is
`(∫ |f| dμ) · sign (f x)`, of constant magnitude wherever `f x ≠ 0`
(`abs_weight_optimalProposal`). -/
-- Not `@[simp]`: it would rewrite away the `weight f (optimalProposal f μ)` form in which the
-- optimal-proposal results below are stated, and would give `weight (f * O) (optimalProposal
-- (f * O) μ)` a different normal form from the equal `weight f (optimalProposal (f * O) μ) * O`.
theorem weight_optimalProposal_apply (f : α → ℝ) (μ : Measure α) (x : α) :
    weight f (optimalProposal f μ) x = (∫ y, |f y| ∂μ) * Real.sign (f x) := by
  rw [weight_apply, toReal_optimalProposal]
  rcases eq_or_ne (∫ y, |f y| ∂μ) 0 with hc | hc
  · simp [hc]
  rcases lt_trichotomy (f x) 0 with h | h | h
  · rw [abs_of_neg h, Real.sign_of_neg h]
    field_simp [h.ne]
  · simp [h]
  · rw [abs_of_pos h, Real.sign_of_pos h]
    field_simp [h.ne']

/-- Against the optimal proposal the weight is `(∫ |f| dμ) · sign f`, as functions. -/
-- Not `@[simp]`, for the same reason as `weight_optimalProposal_apply`.
theorem weight_optimalProposal (f : α → ℝ) (μ : Measure α) :
    weight f (optimalProposal f μ) = fun x => (∫ y, |f y| ∂μ) * Real.sign (f x) :=
  funext (weight_optimalProposal_apply f μ)

/-- Against the optimal proposal, every point where `f` does not vanish has weight of magnitude
`∫ |f| dμ`. -/
theorem abs_weight_optimalProposal {x : α} (hx : f x ≠ 0) :
    |weight f (optimalProposal f μ) x| = ∫ y, |f y| ∂μ := by
  rw [weight_optimalProposal_apply, abs_mul, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  rcases Real.sign_apply_eq_of_ne_zero _ hx with h | h <;> simp [h]

/-- Against the optimal proposal, `f² / g` is `(∫ |f| dμ) |f|`. -/
-- Pre-order (`↓`) so that it fires before `toReal_optimalProposal` rewrites the denominator, which
-- would leave `f x ^ 2 / (|f x| / ∫ |f| dμ)` and lose the case split on `f x = 0`.
@[simp↓]
theorem sq_div_toReal_optimalProposal (f : α → ℝ) (μ : Measure α) (x : α) :
    f x ^ 2 / (optimalProposal f μ x).toReal = (∫ y, |f y| ∂μ) * |f x| := by
  rw [toReal_optimalProposal]
  rcases eq_or_ne (∫ y, |f y| ∂μ) 0 with hc | hc
  · simp [hc]
  rcases eq_or_ne (f x) 0 with h | h
  · simp [h]
  · have : |f x| ≠ 0 := abs_ne_zero.2 h
    rw [← sq_abs]
    field_simp

/-- The weight against the optimal proposal is square-integrable under the optimal proposal law
whenever the target density is integrable. -/
theorem memLp_weight_optimalProposal_two (hf : Integrable f μ) :
    MemLp (weight f (optimalProposal f μ)) 2 (μ.withDensity (optimalProposal f μ)) := by
  rw [memLp_weight_two_iff hf.aemeasurable (aemeasurable_optimalProposal hf.aemeasurable)
    (ae_of_all _ (optimalProposal_lt_top f μ))]
  simpa only [sq_div_toReal_optimalProposal] using hf.abs.const_mul (∫ y, |f y| ∂μ)

/-- **The optimal proposal attains the variance bound.** With the proposal
`|f| / ∫ |f| dμ`, the variance of the weight is exactly `(∫ |f| dμ)² - (∫ f dμ)²`. -/
theorem variance_weight_optimalProposal (hf : Integrable f μ) (hf0 : ∫ x, |f x| ∂μ ≠ 0) :
    variance (weight f (optimalProposal f μ)) (μ.withDensity (optimalProposal f μ)) =
      (∫ x, |f x| ∂μ) ^ 2 - (∫ x, f x ∂μ) ^ 2 := by
  have hg := aemeasurable_optimalProposal (μ := μ) hf.aemeasurable
  have hfg : ∀ᵐ x ∂μ, optimalProposal f μ x = 0 → f x = 0 :=
    ae_of_all _ fun _ => (optimalProposal_eq_zero_iff hf0).1
  have hsq : (fun x => f x ^ 2 / (optimalProposal f μ x).toReal) =
      fun x => (∫ y, |f y| ∂μ) * |f x| := funext (sq_div_toReal_optimalProposal f μ)
  rw [variance_weight hg (lintegral_optimalProposal_eq_one hf hf0) hfg
    (memLp_weight_optimalProposal_two hf), hsq, integral_const_mul]
  ring

/-- **The optimal proposal minimises the variance.** Its weight has variance at most that of the
weight against any normalised proposal density that vanishes only where `f` does and whose weight
is square-integrable. -/
theorem variance_weight_optimalProposal_le_variance_weight (hf : Integrable f μ)
    (hf0 : ∫ x, |f x| ∂μ ≠ 0) (hg : AEMeasurable g μ) (hg1 : ∫⁻ x, g x ∂μ = 1)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) (hw : MemLp (weight f g) 2 (μ.withDensity g)) :
    variance (weight f (optimalProposal f μ)) (μ.withDensity (optimalProposal f μ)) ≤
      variance (weight f g) (μ.withDensity g) := by
  rw [variance_weight_optimalProposal hf hf0]
  exact sq_integral_abs_sub_sq_integral_le_variance_weight hg hg1 hfg hw

/-- For a non-negative target density, the optimal proposal has zero variance. -/
theorem variance_weight_optimalProposal_eq_zero_of_nonneg (hf : Integrable f μ)
    (hf0 : ∫ x, |f x| ∂μ ≠ 0) (hpos : 0 ≤ᵐ[μ] f) :
    variance (weight f (optimalProposal f μ)) (μ.withDensity (optimalProposal f μ)) = 0 := by
  rw [variance_weight_optimalProposal hf hf0,
    integral_congr_ae (hpos.mono fun x hx => abs_of_nonneg hx), sub_self]

/-- For an observable with `f O ≥ 0`, the optimal proposal `|f O| / ∫ |f O| dμ` gives the
weighted value `weight f (optimalProposal (f * O) μ) * O` zero variance. -/
theorem variance_weight_mul_optimalProposal_eq_zero_of_nonneg {O : α → ℝ}
    (hf : Integrable (f * O) μ) (hf0 : ∫ x, |f x * O x| ∂μ ≠ 0) (hpos : 0 ≤ᵐ[μ] f * O) :
    variance (weight f (optimalProposal (f * O) μ) * O)
      (μ.withDensity (optimalProposal (f * O) μ)) = 0 := by
  rw [← weight_mul]
  exact variance_weight_optimalProposal_eq_zero_of_nonneg hf hf0 hpos

/-- **The optimal proposal for an observable.** With the proposal `|f O| / ∫ |f O| dμ`, the
weighted value `weight f (optimalProposal (f * O) μ) * O` has variance exactly
`(∫ |f O| dμ)² - (∫ f O dμ)²`. -/
theorem variance_weight_mul_optimalProposal {O : α → ℝ} (hf : Integrable (f * O) μ)
    (hf0 : ∫ x, |f x * O x| ∂μ ≠ 0) :
    variance (weight f (optimalProposal (f * O) μ) * O)
        (μ.withDensity (optimalProposal (f * O) μ)) =
      (∫ x, |f x * O x| ∂μ) ^ 2 - (∫ x, f x * O x ∂μ) ^ 2 := by
  rw [← weight_mul]
  exact variance_weight_optimalProposal hf hf0

/-- **The optimal proposal for an observable minimises its variance.** With the proposal
`|f O| / ∫ |f O| dμ`, the weight times `O` has variance at most that of `weight f g * O` for any
normalised proposal density `g` that vanishes only where `f O` does and makes `weight f g * O`
square-integrable. -/
theorem variance_weight_mul_optimalProposal_le_variance_weight_mul {O : α → ℝ}
    (hf : Integrable (f * O) μ) (hf0 : ∫ x, |f x * O x| ∂μ ≠ 0) (hg : AEMeasurable g μ)
    (hg1 : ∫⁻ x, g x ∂μ = 1) (hfg : ∀ᵐ x ∂μ, g x = 0 → f x * O x = 0)
    (hw : MemLp (weight f g * O) 2 (μ.withDensity g)) :
    variance (weight f (optimalProposal (f * O) μ) * O)
        (μ.withDensity (optimalProposal (f * O) μ)) ≤
      variance (weight f g * O) (μ.withDensity g) := by
  rw [variance_weight_mul_optimalProposal hf hf0]
  exact sq_integral_abs_sub_sq_integral_le_variance_weight_mul hg hg1 hfg hw

section Estimator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α}

/-- **The estimator is unbiased for every sample size.** For an integrable target density `f` and
draws `X i` from the proposal law, the integral of the average weight of the first `n ≥ 1` draws
is `∫ f dμ`; it is the expectation when `P` is a probability measure. No independence is
needed. -/
theorem integral_inv_mul_sum_weight (hf : Integrable f μ) (hg : AEMeasurable g μ)
    (hg_top : ∀ᵐ x ∂μ, g x < ∞) (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0)
    (hX : ∀ i, HasLaw (X i) (μ.withDensity g) P) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, weight f g (X i ω) ∂P = ∫ x, f x ∂μ := by
  simpa only [smul_eq_mul, integral_weight hg hg_top hfg] using
    MonteCarlo.integral_inv_smul_sum ((integrable_weight_iff hg hg_top hfg).2 hf) hX hn

/-- **The estimator converges almost surely.** For an integrable target density `f` and pairwise
independent draws `X i` from the proposal law, the average weight
`(1/n) ∑_{i < n} weight f g (X i)` converges almost surely to `∫ f dμ`. This is Mathlib's
strong law of large numbers applied to the weights. -/
theorem ae_tendsto_inv_mul_sum_weight (hf : Integrable f μ) (hg : AEMeasurable g μ)
    (hg_top : ∀ᵐ x ∂μ, g x < ∞) (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0)
    (hX : ∀ i, HasLaw (X i) (μ.withDensity g) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, weight f g (X i ω)) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  simpa only [smul_eq_mul, integral_weight hg hg_top hfg] using
    MonteCarlo.ae_tendsto_inv_smul_sum ((integrable_weight_iff hg hg_top hfg).2 hf) hX hindep

end Estimator

end EpsilonEridani.ImportanceSampling
