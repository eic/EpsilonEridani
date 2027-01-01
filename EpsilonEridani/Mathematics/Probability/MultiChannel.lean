/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Probability.ImportanceSampling
public import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Multi-channel importance sampling

A target density `f` with several peaks is rarely well matched by a single proposal. Multi-channel
sampling takes finitely many *channel* densities `g i` against `μ`, each adapted to one feature of
`f`, and *channel weights* `a i ≥ 0`. It draws a channel `i` with probability `a i` and then a
point from `μ.withDensity (g i)`. The point is weighted against the mixture
`MultiChannel.mixture a g = ∑ i, a i • g i`, not against the channel that produced it.

* `withDensity_mixture`: the law `μ.withDensity (mixture a g)` is the finite mixture
  `∑ i, a i • μ.withDensity (g i)` of the channel laws.
* `withDensity_mixture_eq_finiteMixtureMeasure`: for channel weights given by a probability
  vector `p`, that law is TauCeti's finite mixture `TauCeti.Probability.finiteMixtureMeasure p` of
  the channel laws.
* `bind_categoricalMeasure_withDensity`: drawing a channel from the categorical law of a
  probability vector `p` and then a point from that channel's law gives a point with law
  `μ.withDensity (mixture (fun i => p.weights i) g)`, through TauCeti's
  `TauCeti.Probability.finiteMixtureMeasure_eq_bind`. So the two-stage construction is an
  importance sampler with the mixture as its proposal density, which is a normalised density when
  the channel weights lie in the standard simplex and every channel is normalised
  (`lintegral_mixture_eq_one`).
* `integral_weight_mixture`: for finite channel weights and almost everywhere finite channels, the
  integral of the weight against the law of the mixture is `∫ f dμ` (the mean weight, for channel
  weights in the simplex and normalised channels) as soon as the mixture vanishes only where `f`
  does. When every channel weight is non-zero this holds as soon
  as the channels *jointly* cover the support of `f`: no single channel needs to
  (`ae_mixture_eq_zero_imp`).
* `variance_weight_mixture`: for channel weights in the simplex, normalised channels, a mixture
  vanishing only where `f` does and a square-integrable weight, the variance of the weight, as a
  function of the channel weights, is `∫ f² / ∑ i, a i g i dμ - (∫ f dμ)²`.

Choosing the channel weights to minimise that variance is the adaptive step of multi-channel
sampling. Kleiss and Pittau characterise the optimum through the *channel moments*
`channelMoment f μ a g i`, the second moments `W_i(a) = ∫ w_a² d(μ.withDensity (g i))` of the
weight `w_a = weight f (mixture a g)` under each channel's law, equal to `∫⁻ w_a² · g i dμ` for an
almost everywhere finite channel (`channelMoment_eq_lintegral`). Their `a`-average is the second
moment `M(a) = weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g))` of the weight;
their `b`-average is the second moment of `w_a` under the law of the mixture for `b`
(`sum_mul_channelMoment`). Comparing `w_a` and `w_b` pointwise gives, for any channel weights `b`
whose mixture vanishes only where `f` does, `2 M(a) ≤ M(b) + ∑ i, b i W_i(a)`
(`two_mul_weightSecondMoment_mixture_le`). Hence:

* `weightSecondMoment_mixture_le_of_channelMoment_le`: if no channel moment at `a` exceeds the
  finite second moment `M(a)`, then `M(a) ≤ M(b)` for every `b` in the simplex whose mixture
  vanishes only where `f` does. When `a` itself lies in the simplex and its mixture vanishes only
  where `f` does, `a` therefore minimises the second moment over that class.
* `weightSecondMoment_mixture_le_of_channelMoment_eq`: in particular, if `a` lies in the simplex
  and all channel moments at `a` take a common finite value, then `M(a) ≤ M(b)` for every such `b`,
  and that common value is `M(a)` (`weightSecondMoment_mixture_eq_of_channelMoment_eq`).
* `variance_weight_mixture_le_of_channelMoment_le` and
  `variance_weight_mixture_le_of_channelMoment_eq`: for normalised channels, the same comparison
  for the variance against every `b` in the simplex whose weight is square-integrable; both
  mixtures are required to vanish only where `f` does, so `a` minimises the variance over that
  class.
* `channelMoment_eq_of_ae_eq_mul_mixture`: for a target proportional to the mixture,
  `f = c · ∑ i, a i g i`, with finite channel weights in the simplex, all non-zero, and normalised,
  almost everywhere finite channels, every channel moment is `c²`, so the condition is met.

This is the sufficient half of the Kleiss–Pittau condition. The necessary half, that the channel
moments are equal at an interior minimum, needs differentiation of the second moment in the
channel weights and is not proved here.

## References

* R. Kleiss and R. Pittau, *Weight optimization in multichannel Monte Carlo*,
  Comput. Phys. Commun. 83 (1994) 141.
* A. B. Owen, *Monte Carlo theory, methods and examples* (2013), §9.11, for mixture importance
  sampling.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EpsilonEridani.MultiChannel

open ImportanceSampling

variable {ι α : Type*} [Fintype ι] {a b : ι → ℝ≥0∞} {g : ι → α → ℝ≥0∞} {f : α → ℝ}

/-- The multi-channel proposal density `∑ i, a i * g i x` of the channel densities `g i` with
channel weights `a i`. -/
def mixture (a : ι → ℝ≥0∞) (g : ι → α → ℝ≥0∞) (x : α) : ℝ≥0∞ := ∑ i, a i * g i x

/-- Unfolds `mixture`; the body of `mixture` is not exposed outside this module. -/
theorem mixture_apply (a : ι → ℝ≥0∞) (g : ι → α → ℝ≥0∞) (x : α) :
    mixture a g x = ∑ i, a i * g i x :=
  (rfl)

/-- The mixture as a function is the weighted sum `∑ i, a i • g i` of the channel densities. -/
theorem mixture_eq_sum (a : ι → ℝ≥0∞) (g : ι → α → ℝ≥0∞) : mixture a g = ∑ i, a i • g i := by
  ext x
  simp [mixture_apply]

/-- The mixture vanishes at `x` exactly when every channel of non-zero weight vanishes there. -/
@[simp]
theorem mixture_eq_zero_iff {x : α} : mixture a g x = 0 ↔ ∀ i, a i = 0 ∨ g i x = 0 := by
  simp [mixture_apply]

/-- The mixture of finite channel weights is finite wherever every channel is. -/
theorem mixture_ne_top {x : α} (ha : ∀ i, a i ≠ ∞) (hg : ∀ i, g i x ≠ ∞) : mixture a g x ≠ ∞ := by
  rw [mixture_apply, ENNReal.sum_ne_top]
  exact fun i _ => ENNReal.mul_ne_top (ha i) (hg i)

variable [MeasurableSpace α] {μ : Measure α}

/-- The mixture of measurable channels is measurable. -/
@[fun_prop]
theorem measurable_mixture (hg : ∀ i, Measurable (g i)) : Measurable (mixture a g) := by
  simp_rw [funext (mixture_apply a g)]
  fun_prop

/-- The mixture of almost everywhere measurable channels is almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_mixture (hg : ∀ i, AEMeasurable (g i) μ) : AEMeasurable (mixture a g) μ := by
  simp_rw [funext (mixture_apply a g)]
  fun_prop

/-- The mixture of finite channel weights is almost everywhere finite when every channel is. -/
theorem ae_mixture_lt_top (ha : ∀ i, a i ≠ ∞) (hg_top : ∀ i, ∀ᵐ x ∂μ, g i x < ∞) :
    ∀ᵐ x ∂μ, mixture a g x < ∞ := by
  filter_upwards [ae_all_iff.2 hg_top] with x hx
  exact (mixture_ne_top ha fun i => (hx i).ne).lt_top

/-- **Joint coverage suffices.** If every channel weight is non-zero and, almost everywhere, `f`
vanishes where all channels do, then the mixture vanishes only where `f` does. -/
theorem ae_mixture_eq_zero_imp (ha : ∀ i, a i ≠ 0)
    (hcover : ∀ᵐ x ∂μ, (∀ i, g i x = 0) → f x = 0) :
    ∀ᵐ x ∂μ, mixture a g x = 0 → f x = 0 := by
  filter_upwards [hcover] with x hx h0
  exact hx fun i => (mixture_eq_zero_iff.1 h0 i).resolve_left (ha i)

/-- The integral of the mixture is the weighted sum of the channel integrals. -/
theorem lintegral_mixture (hg : ∀ i, AEMeasurable (g i) μ) :
    ∫⁻ x, mixture a g x ∂μ = ∑ i, a i * ∫⁻ x, g i x ∂μ := by
  simp_rw [mixture_apply]
  rw [lintegral_finsetSum' _ fun i _ => (hg i).const_mul (a i)]
  simp_rw [lintegral_const_mul'' _ (hg _)]

/-- The mixture of normalised channels with channel weights in the standard simplex is a
normalised density. -/
theorem lintegral_mixture_eq_one (ha : ∑ i, a i = 1) (hg : ∀ i, AEMeasurable (g i) μ)
    (hg1 : ∀ i, ∫⁻ x, g i x ∂μ = 1) : ∫⁻ x, mixture a g x ∂μ = 1 := by
  simp [lintegral_mixture hg, hg1, ha]

/-- **The law of the mixture.** The measure with the mixture as density is the combination of the
channel laws `μ.withDensity (g i)` with the channel weights. -/
theorem withDensity_mixture (hg : ∀ i, AEMeasurable (g i) μ) :
    μ.withDensity (mixture a g) = ∑ i, a i • μ.withDensity (g i) := by
  ext s hs
  rw [withDensity_apply _ hs, lintegral_mixture fun i => (hg i).restrict]
  simp [withDensity_apply _ hs]

/-- For channel weights given by a probability vector `p`, the law of the mixture is TauCeti's
finite mixture `TauCeti.Probability.finiteMixtureMeasure p` of the channel laws, so TauCeti's
mixture API (for instance `TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure`)
applies to it. -/
theorem withDensity_mixture_eq_finiteMixtureMeasure (p : Convexity.StdSimplex NNReal ι)
    (hg : ∀ i, AEMeasurable (g i) μ) :
    μ.withDensity (mixture (fun i => p.weights i) g) =
      TauCeti.Probability.finiteMixtureMeasure p (fun i => μ.withDensity (g i)) := by
  rw [TauCeti.Probability.finiteMixtureMeasure_def, withDensity_mixture hg]

/-- **The two-stage sampler.** Drawing a channel `i` from the categorical law of a probability
vector `p` and then a point from the channel law `μ.withDensity (g i)` gives a point whose law has
the mixture with channel weights `p.weights i` as its density. -/
theorem bind_categoricalMeasure_withDensity [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex NNReal ι) (hg : ∀ i, AEMeasurable (g i) μ) :
    (TauCeti.Probability.categoricalMeasure p).bind (fun i => μ.withDensity (g i)) =
      μ.withDensity (mixture (fun i => p.weights i) g) := by
  rw [withDensity_mixture_eq_finiteMixtureMeasure p hg,
    TauCeti.Probability.finiteMixtureMeasure_eq_bind]

/-- **Unbiasedness of multi-channel sampling.** For finite channel weights, almost everywhere
finite channels, and a mixture vanishing only where `f` does, the integral of the multi-channel
weight against the law of the mixture is `∫ f dμ`. For channel weights in the simplex and
normalised channels this is the statement that the mean weight is an unbiased estimator of
`∫ f dμ`. When every channel weight is non-zero, `ae_mixture_eq_zero_imp` supplies the coverage
hypothesis from joint coverage by the channels. -/
theorem integral_weight_mixture (ha_top : ∀ i, a i ≠ ∞)
    (hg : ∀ i, AEMeasurable (g i) μ) (hg_top : ∀ i, ∀ᵐ x ∂μ, g i x < ∞)
    (hfa : ∀ᵐ x ∂μ, mixture a g x = 0 → f x = 0) :
    ∫ x, weight f (mixture a g) x ∂μ.withDensity (mixture a g) = ∫ x, f x ∂μ :=
  integral_weight (aemeasurable_mixture hg) (ae_mixture_lt_top ha_top hg_top) hfa

/-- **The variance as a function of the channel weights.** For channel weights in the simplex,
normalised channels, a mixture vanishing only where `f` does, and a square-integrable weight, the
variance of the multi-channel weight is `∫ f² / ∑ i, a i g i dμ - (∫ f dμ)²`. -/
theorem variance_weight_mixture (ha1 : ∑ i, a i = 1) (hg : ∀ i, AEMeasurable (g i) μ)
    (hg1 : ∀ i, ∫⁻ x, g i x ∂μ = 1) (hfa : ∀ᵐ x ∂μ, mixture a g x = 0 → f x = 0)
    (hw : MemLp (weight f (mixture a g)) 2 (μ.withDensity (mixture a g))) :
    variance (weight f (mixture a g)) (μ.withDensity (mixture a g)) =
      ∫ x, f x ^ 2 / (mixture a g x).toReal ∂μ - (∫ x, f x ∂μ) ^ 2 :=
  variance_weight (aemeasurable_mixture hg) (lintegral_mixture_eq_one ha1 hg hg1) hfa hw

/-- The *channel moment* `W_i(a)` of Kleiss and Pittau: the extended second moment of the
multi-channel weight `weight f (mixture a g)` under the law `μ.withDensity (g i)` of channel `i`.
-/
def channelMoment (f : α → ℝ) (μ : Measure α) (a : ι → ℝ≥0∞) (g : ι → α → ℝ≥0∞) (i : ι) :
    ℝ≥0∞ :=
  weightSecondMoment f (mixture a g) (μ.withDensity (g i))

/-- Unfolds `channelMoment`; the body of `channelMoment` is not exposed outside this module. -/
theorem channelMoment_def (f : α → ℝ) (μ : Measure α) (a : ι → ℝ≥0∞) (g : ι → α → ℝ≥0∞)
    (i : ι) :
    channelMoment f μ a g i = weightSecondMoment f (mixture a g) (μ.withDensity (g i)) :=
  (rfl)

/-- **The channel moment as an integral against `μ`.** For an almost everywhere finite channel
`g i`, the channel moment is `∫⁻ w_a² · g i dμ`, with `w_a = weight f (mixture a g)`. -/
theorem channelMoment_eq_lintegral {i : ι} (hg : AEMeasurable (g i) μ)
    (hg_top : ∀ᵐ x ∂μ, g i x < ∞) :
    channelMoment f μ a g i = ∫⁻ x, ENNReal.ofReal (weight f (mixture a g) x ^ 2) * g i x ∂μ := by
  rw [channelMoment_def, weightSecondMoment_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hg hg_top]
  simp only [Pi.mul_apply, mul_comm]

/-- The channel moments at `a` averaged with channel weights `b` give the extended second moment
of the multi-channel weight for `a` under the law of the mixture for `b`. For `b = a` this is the
second moment of the weight under its own law. -/
theorem sum_mul_channelMoment (hg : ∀ i, AEMeasurable (g i) μ) :
    ∑ i, b i * channelMoment f μ a g i =
      weightSecondMoment f (mixture a g) (μ.withDensity (mixture b g)) := by
  simp [withDensity_mixture hg, channelMoment_def]

/-- **Comparison of channel weights.** For any channel weights `a` and `b`, with the mixture for
`b` vanishing only where `f` does, twice the extended second moment of the weight for `a` is at
most the one for `b` plus the `b`-average of the channel moments at `a`. -/
theorem two_mul_weightSecondMoment_mixture_le (hf : AEMeasurable f μ)
    (hg : ∀ i, AEMeasurable (g i) μ) (hfb : ∀ᵐ x ∂μ, mixture b g x = 0 → f x = 0) :
    2 * weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)) ≤
      weightSecondMoment f (mixture b g) (μ.withDensity (mixture b g)) +
        ∑ i, b i * channelMoment f μ a g i := by
  rw [sum_mul_channelMoment hg]
  exact two_mul_weightSecondMoment_le hf (aemeasurable_mixture hg) (aemeasurable_mixture hg) hfb

/-- **The Kleiss–Pittau condition, sufficient half.** If no channel moment at the channel weights
`a` exceeds the (finite) extended second moment of the weight for `a`, then that second moment is
at most the one for any channel weights `b` in the simplex whose mixture vanishes only where `f`
does. When `a` itself lies in the simplex and its mixture vanishes only where `f` does, `a`
therefore minimises the second moment over that class. -/
theorem weightSecondMoment_mixture_le_of_channelMoment_le (hb1 : ∑ i, b i = 1)
    (hf : AEMeasurable f μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hfb : ∀ᵐ x ∂μ, mixture b g x = 0 → f x = 0)
    (hW : ∀ i, channelMoment f μ a g i ≤
      weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)))
    (hM : weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)) ≠ ∞) :
    weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)) ≤
      weightSecondMoment f (mixture b g) (μ.withDensity (mixture b g)) := by
  set M := weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g))
  refine weightSecondMoment_le_of_le hf (aemeasurable_mixture hg) (aemeasurable_mixture hg) hfb ?_
    hM
  rw [← sum_mul_channelMoment hg]
  calc ∑ i, b i * channelMoment f μ a g i ≤ ∑ i, b i * M := by gcongr with i; exact hW i
    _ = M := by rw [← sum_mul, hb1, one_mul]

/-- If all channel moments at channel weights `a` in the simplex are equal, their common value is
the extended second moment of the weight for `a`. -/
theorem weightSecondMoment_mixture_eq_of_channelMoment_eq (ha1 : ∑ i, a i = 1)
    (hg : ∀ i, AEMeasurable (g i) μ) {c : ℝ≥0∞} (hW : ∀ i, channelMoment f μ a g i = c) :
    weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)) = c := by
  rw [← sum_mul_channelMoment hg]
  simp [hW, ← sum_mul, ha1]

/-- **A target proportional to the mixture.** If `f = c · ∑ i, a i g i` almost everywhere, for
finite channel weights with `a i ≠ 0` and almost everywhere finite channels, then the channel
moment of channel `i` is `c² ∫ g i dμ`. For normalised channels and all channel weights non-zero,
all channel moments are then equal to `c²`, so such channel weights in the simplex satisfy the
hypothesis of `weightSecondMoment_mixture_le_of_channelMoment_eq`. -/
theorem channelMoment_eq_of_ae_eq_mul_mixture (i : ι) (ha : a i ≠ 0) (ha_top : ∀ i, a i ≠ ∞)
    (hg : AEMeasurable (g i) μ) (hg_top : ∀ i, ∀ᵐ x ∂μ, g i x < ∞) {c : ℝ}
    (hfc : ∀ᵐ x ∂μ, f x = c * (mixture a g x).toReal) :
    channelMoment f μ a g i = ENNReal.ofReal (c ^ 2) * ∫⁻ x, g i x ∂μ := by
  rw [channelMoment_eq_lintegral hg (hg_top i), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hfc, ae_mixture_lt_top ha_top hg_top] with x hfx hmx
  rcases eq_or_ne (g i x) 0 with h0 | h0
  · simp [h0]
  · -- Channel `i` is non-zero at `x`, so the mixture is too and the weight is `c`.
    have hm0 : mixture a g x ≠ 0 := fun h => h0 ((mixture_eq_zero_iff.1 h i).resolve_left ha)
    rw [weight_apply, hfx, mul_div_cancel_right₀ _ (ENNReal.toReal_ne_zero.2 ⟨hm0, hmx.ne⟩)]

/-- **Equal channel moments are optimal.** If all channel moments at channel weights `a` in the
simplex take a common finite value, then the extended second moment of the weight for `a` is at
most the one for any channel weights `b` in the simplex whose mixture vanishes only where `f` does.
When the mixture for `a` also vanishes only where `f` does, `a` therefore minimises the second
moment over that class. -/
theorem weightSecondMoment_mixture_le_of_channelMoment_eq (ha1 : ∑ i, a i = 1)
    (hb1 : ∑ i, b i = 1) (hf : AEMeasurable f μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hfb : ∀ᵐ x ∂μ, mixture b g x = 0 → f x = 0)
    {c : ℝ≥0∞} (hW : ∀ i, channelMoment f μ a g i = c) (hc : c ≠ ∞) :
    weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)) ≤
      weightSecondMoment f (mixture b g) (μ.withDensity (mixture b g)) := by
  have hM := weightSecondMoment_mixture_eq_of_channelMoment_eq ha1 hg hW
  exact weightSecondMoment_mixture_le_of_channelMoment_le hb1 hf hg hfb
    (fun i => ((hW i).trans hM.symm).le) (hM ▸ hc)

/-- **The Kleiss–Pittau condition for the variance.** For normalised channels, if no channel
moment at the channel weights `a` in the simplex exceeds the finite extended second moment of the
weight for `a`, then the variance of the weight for `a` is at most the variance for any channel
weights `b` in the simplex with a square-integrable weight. Both mixtures are to vanish only where
`f` does. -/
theorem variance_weight_mixture_le_of_channelMoment_le (ha1 : ∑ i, a i = 1)
    (hb1 : ∑ i, b i = 1) (hf : AEMeasurable f μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hg1 : ∀ i, ∫⁻ x, g i x ∂μ = 1) (hfa : ∀ᵐ x ∂μ, mixture a g x = 0 → f x = 0)
    (hfb : ∀ᵐ x ∂μ, mixture b g x = 0 → f x = 0)
    (hW : ∀ i, channelMoment f μ a g i ≤
      weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)))
    (hM : weightSecondMoment f (mixture a g) (μ.withDensity (mixture a g)) ≠ ∞)
    (hwb : MemLp (weight f (mixture b g)) 2 (μ.withDensity (mixture b g))) :
    variance (weight f (mixture a g)) (μ.withDensity (mixture a g)) ≤
      variance (weight f (mixture b g)) (μ.withDensity (mixture b g)) := by
  exact variance_weight_le_of_weightSecondMoment_le hf (aemeasurable_mixture hg)
    (aemeasurable_mixture hg) (lintegral_mixture_eq_one ha1 hg hg1)
    (lintegral_mixture_eq_one hb1 hg hg1) hfa hfb
    (weightSecondMoment_mixture_le_of_channelMoment_le hb1 hf hg hfb hW hM) hwb

/-- **Equal channel moments minimise the variance.** For normalised channels, channel weights `a`
in the simplex at which all channel moments take a common finite value give a variance of the
weight at most the variance for any channel weights `b` in the simplex with a square-integrable
weight. Both mixtures are to vanish only where `f` does. -/
theorem variance_weight_mixture_le_of_channelMoment_eq (ha1 : ∑ i, a i = 1)
    (hb1 : ∑ i, b i = 1) (hf : AEMeasurable f μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hg1 : ∀ i, ∫⁻ x, g i x ∂μ = 1) (hfa : ∀ᵐ x ∂μ, mixture a g x = 0 → f x = 0)
    (hfb : ∀ᵐ x ∂μ, mixture b g x = 0 → f x = 0) {c : ℝ≥0∞}
    (hW : ∀ i, channelMoment f μ a g i = c) (hc : c ≠ ∞)
    (hwb : MemLp (weight f (mixture b g)) 2 (μ.withDensity (mixture b g))) :
    variance (weight f (mixture a g)) (μ.withDensity (mixture a g)) ≤
      variance (weight f (mixture b g)) (μ.withDensity (mixture b g)) := by
  have hM := weightSecondMoment_mixture_eq_of_channelMoment_eq ha1 hg hW
  exact variance_weight_mixture_le_of_channelMoment_le ha1 hb1 hf hg hg1 hfa hfb
    (fun i => ((hW i).trans hM.symm).le) (hM ▸ hc) hwb

end EpsilonEridani.MultiChannel
