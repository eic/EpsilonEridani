/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Measure.Prod
public import EpsilonEridani.Mathematics.Probability.Distributions.Uniform.Basic
public import EpsilonEridani.Mathematics.Probability.FirstSuccess

/-!
# Acceptance–rejection sampling

The acceptance–rejection method draws from a target density `f` using a proposal density `g`
it can already sample and a constant `c > 0`: draw `x` from `g`, draw an independent uniform
variate `u` on `[0, 1]`, and accept `x` when `u ≤ f x / (c * g x)`. This file states what that
construction produces as a theorem about measures.

One trial is a point `(x, u)` distributed according to `trialLaw μ g`, the product of the
proposal law `μ.withDensity g` with the standard uniform law
`TauCeti.Probability.uniformMeasure 0 1`. The event that the trial is accepted is
`acceptSet f g c`, and the law of the accepted variate is `acceptedLaw μ f g c`, the first
marginal of the trial law conditioned on acceptance. For a normalised proposal, when the
acceptance probability is nonzero (that is, `∫⁻ min f (c * g) ≠ 0`), running the algorithm on a
sequence of independent trials and stopping at the first acceptance returns a variate with exactly
this law, after a geometric number of rejections.

Outside the results on running the algorithm, which need a normalised proposal (a probability
trial law), nothing here assumes that `g` is normalised against `μ`, so the trial law's measure
of the acceptance event is a mass, not necessarily a probability. It is the acceptance probability
exactly when the proposal law `μ.withDensity g` is a probability measure, in which case the
trial law is one too.

Every density is read through `ENNReal.ofReal`, so negative values of the target `f`, of the
proposal `g` and of the clipped target `min f (c * g)` all count as `0`. Accordingly "`f`
normalised" means the positive part of `f` normalised, and likewise for `min f (c * g)`; this is
what lets the results below carry no sign hypothesis on `f` or `g`.

## Main results

* `AcceptReject.fst_restrict_trialLaw_acceptSet`: the accepted part of the trial law,
  projected to the proposal, is `μ.withDensity (min f (c * g) / c)`, with no bound and no sign
  hypothesis.
* `AcceptReject.fst_restrict_trialLaw_acceptSet_compl`: the rejected part of the trial law,
  projected to the proposal, is `μ.withDensity (min (g - f / c) g)`, again with no bound and no
  sign hypothesis.
* `AcceptReject.trialLaw_acceptSet`: the trial law's measure of the acceptance event is
  `∫⁻ min f (c * g) / c`.
* `AcceptReject.acceptedLaw_eq_smul_withDensity_min`: the accepted law is `min f (c * g)`
  normalised.
* `AcceptReject.isProbabilityMeasure_acceptedLaw_of_lintegral_min`: the accepted law is a
  probability measure once `min f (c * g)` has positive, finite mass.
* `AcceptReject.ofReal_min_ae_eq_of_ae_le`: when `f` is majorised by `h` almost everywhere, the
  clipped density `min f h` agrees with `f` almost everywhere; the case `h = c * g` is the one
  the acceptance–rejection results consume.
* `AcceptReject.acceptedLaw_eq_smul_withDensity_of_ae_le`: when `f ≤ c * g` almost everywhere,
  the accepted law is `f` normalised.
* `AcceptReject.measureReal_trialLaw_acceptSet`: the same mass as a real number,
  `(∫⁻ min f (c * g)).toReal / c`.
* `AcceptReject.measureReal_trialLaw_acceptSet_of_ae_le`: for an integrable, almost everywhere
  non-negative target with `f ≤ c * g` almost everywhere, the trial law's measure of the
  acceptance event is `(∫ f) / c`.
* `AcceptReject.acceptedLaw_ne_smul_withDensity_of_measure_lt_ne_zero_of_measure_le_ne_zero`:
  the silent bias. For a target of finite mass, when the bound fails on a set of positive measure
  where `f` is positive and holds on a set of positive measure where `f` is positive, the accepted
  law is not `f` normalised; no sign hypothesis on the proposal is needed. The second set
  hypothesis cannot be dropped: for `f = 2 * g` and `c = 1` the bound fails wherever `g` is
  positive, every proposal is accepted, and the accepted law is nevertheless `f` normalised.
* `AcceptReject.hasLaw_untopA_hittingAfter_acceptSet`: for a normalised proposal, the number of
  trials rejected before the first acceptance is geometric, with success probability the
  acceptance probability `(∫⁻ min f (c * g)).toReal / c`, provided it is nonzero;
  `AcceptReject.hasLaw_untopA_hittingAfter_acceptSet_of_ae_le` is the case `f ≤ c * g`, with
  success probability `(∫⁻ f).toReal / c`.
* `AcceptReject.hasLaw_fst_apply_untopA_hittingAfter_acceptSet`: for a normalised proposal, the
  proposal of the first accepted trial has the law `acceptedLaw μ f g c`, provided the clipped
  target `min f (c * g)` has nonzero mass;
  `AcceptReject.hasLaw_fst_apply_untopA_hittingAfter_acceptSet_of_ae_le` is the case
  `f ≤ c * g`, where the output law is `f` normalised, provided the target has nonzero mass, and
  so does not depend on `c`.
* `AcceptReject.integral_untopA_hittingAfter_acceptSet_add_one` and
  `AcceptReject.integral_untopA_hittingAfter_acceptSet_add_one_of_ae_le`: for a normalised
  proposal, the expected number of trials, the accepted one included, is
  `c / (∫⁻ min f (c * g)).toReal`, provided the clipped target has nonzero mass, and
  `c / (∫⁻ f).toReal` when `f ≤ c * g`, provided the target has nonzero mass, so that a looser
  bound costs proportionally more trials.
* `AcceptReject.isProbabilityMeasure_trialLaw_of_lintegral_eq_one`: a proposal density
  normalised against `μ` gives a probability trial law.
* `AcceptReject.isProbabilityMeasure_trialLaw_one`: the trial law of a proposal of constant
  density `1` drawn from a probability measure is a probability measure; in particular the
  trial law of the worked examples, whose proposal is uniform on `[0, 1]`, is one.
* `AcceptReject.acceptedLaw_one_add_sq_div_two_eq_smul_withDensity` and
  `AcceptReject.measureReal_trialLaw_acceptSet_one_add_sq_div_two`: a uniform proposal on
  `[0, 1]` with bound `1` accepts the target `(1 + z ^ 2) / 2` with probability `2 / 3`, and the
  accepted law is the target normalised, a probability measure by
  `AcceptReject.isProbabilityMeasure_acceptedLaw_one_add_sq_div_two`.
* `AcceptReject.acceptedLaw_two_mul_bound_three_div_two_eq_smul_withDensity_min`,
  `AcceptReject.measureReal_trialLaw_acceptSet_two_mul_bound_three_div_two` and
  `AcceptReject.acceptedLaw_two_mul_bound_three_div_two_ne_withDensity`: a bound that is too
  small. Sampling `2 * z` on `[0, 1]` against the bound `3 / 2` accepts with probability `5 / 8`,
  yields `min (2 * z) (3 / 2)` normalised, of mass `15 / 16`, a probability measure by
  `AcceptReject.isProbabilityMeasure_acceptedLaw_two_mul_bound_three_div_two` — and the accepted
  law is not the target's own law (the target `2 * z` has mass `1`, so it is already normalised),
  the silent bias realised.
* `AcceptReject.lintegral_ofReal_one_add_sq_div_two_uniformMeasure_zero_one`,
  `AcceptReject.lintegral_ofReal_min_two_mul_three_div_two_uniformMeasure_zero_one` and
  `AcceptReject.lintegral_ofReal_two_mul_uniformMeasure_zero_one`: the integrals of the example
  targets, the clipped one and the unclipped `2 * z`, against the standard uniform law, with
  `AcceptReject.ae_one_add_sq_div_two_le_one_mul_one_uniformMeasure_zero_one`, the bound of the
  first.

The bound hypothesis is taken almost everywhere. A bound checked at every point, which is what
an implementation can verify, is the case `Filter.Eventually.of_forall`.

## References

* J. von Neumann, "Various techniques used in connection with random digits", National Bureau
  of Standards Applied Mathematics Series 12 (1951) 36.
* L. Devroye, *Non-Uniform Random Variate Generation*, Springer (1986), §II.3.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

namespace AcceptReject

/-- The joint law of one acceptance–rejection trial: a proposal `x` with density `g` against
`μ`, and an independent uniform variate `u` on `[0, 1]`. Negative values of `g` are read
as `0`, as are negative values of the target `f` in every law built from the trial below. When
`μ.withDensity g` is a probability measure, so is the trial law. -/
def trialLaw (μ : Measure α) (g : α → ℝ) : Measure (α × ℝ) :=
  (μ.withDensity fun x => ENNReal.ofReal (g x)).prod (uniformMeasure 0 1)

theorem trialLaw_def (μ : Measure α) (g : α → ℝ) :
    trialLaw μ g = (μ.withDensity fun x => ENNReal.ofReal (g x)).prod (uniformMeasure 0 1) :=
  (rfl)

/-- The trial law of a proposal of constant density `1` is the proposal measure itself times the
standard uniform law: a density-`1` proposal leaves the proposal measure unchanged. This is the
trial law of the worked examples below. -/
theorem trialLaw_one (μ : Measure α) :
    trialLaw μ (fun _ => 1) = μ.prod (uniformMeasure 0 1) := by
  rw [trialLaw_def]
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul]

/-- An s-finite proposal measure gives an s-finite trial law, with no hypothesis on the
proposal density `g`: `Measure.withDensity` preserves s-finiteness. Mathlib's `SFinite` side
conditions are therefore discharged by synthesis even when `g` is not normalised against
`μ`. -/
instance sfinite_trialLaw (μ : Measure α) [SFinite μ] (g : α → ℝ) :
    SFinite (trialLaw μ g) := by
  rw [trialLaw_def]
  infer_instance

/-- A finite proposal law gives a finite trial law. -/
instance isFiniteMeasure_trialLaw (μ : Measure α) (g : α → ℝ)
    [IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (g x))] :
    IsFiniteMeasure (trialLaw μ g) := by
  rw [trialLaw_def]
  infer_instance

/-- A probability proposal law gives a probability trial law. -/
instance isProbabilityMeasure_trialLaw (μ : Measure α) (g : α → ℝ)
    [IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x))] :
    IsProbabilityMeasure (trialLaw μ g) := by
  rw [trialLaw_def]
  infer_instance

/-- A proposal density `g` normalised against `μ` gives a probability trial law. -/
theorem isProbabilityMeasure_trialLaw_of_lintegral_eq_one {μ : Measure α} {g : α → ℝ}
    (hg : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = 1) : IsProbabilityMeasure (trialLaw μ g) :=
  have : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hg]⟩
  inferInstance

/-- The trial law of a proposal of constant density `1` drawn from a probability measure is a
probability measure: the proposal law is the measure itself. In particular the trial law of the
worked examples, whose proposal is uniform on `[0, 1]` with density `1`, is a probability
measure, so their acceptance masses are probabilities. -/
instance isProbabilityMeasure_trialLaw_one (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (trialLaw μ (fun _ => 1)) := by
  rw [trialLaw_one]
  infer_instance

/-- The proposal is the first marginal of the trial law. -/
@[simp]
theorem fst_trialLaw (μ : Measure α) (g : α → ℝ) :
    (trialLaw μ g).fst = μ.withDensity fun x => ENNReal.ofReal (g x) := by
  simp [trialLaw_def]

/-- The acceptance event of a trial with target `f`, proposal `g` and bound constant `c`: the
uniform variate lies below the acceptance ratio `f x / (c * g x)`. -/
def acceptSet (f g : α → ℝ) (c : ℝ) : Set (α × ℝ) :=
  {p | p.2 ≤ f p.1 / (c * g p.1)}

omit [MeasurableSpace α] in
theorem acceptSet_def (f g : α → ℝ) (c : ℝ) :
    acceptSet f g c = {p : α × ℝ | p.2 ≤ f p.1 / (c * g p.1)} :=
  (rfl)

omit [MeasurableSpace α] in
@[simp]
theorem mem_acceptSet {f g : α → ℝ} {c : ℝ} {p : α × ℝ} :
    p ∈ acceptSet f g c ↔ p.2 ≤ f p.1 / (c * g p.1) :=
  Iff.rfl

omit [MeasurableSpace α] in
/-- The rejection event of a trial, the complement of the acceptance event: the uniform variate
lies above the acceptance ratio `f x / (c * g x)`. -/
theorem compl_acceptSet (f g : α → ℝ) (c : ℝ) :
    (acceptSet f g c)ᶜ = {p : α × ℝ | f p.1 / (c * g p.1) < p.2} := by
  ext p
  simp

@[measurability]
theorem measurableSet_acceptSet {f g : α → ℝ} (c : ℝ) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (acceptSet f g c) :=
  measurableSet_le measurable_snd
    ((hf.comp measurable_fst).div ((hg.comp measurable_fst).const_mul c))

/-- The law of the accepted variate: the proposal marginal of the trial law conditioned on the
acceptance event. -/
def acceptedLaw (μ : Measure α) (f g : α → ℝ) (c : ℝ) : Measure α :=
  ((trialLaw μ g)[|acceptSet f g c]).fst

theorem acceptedLaw_def (μ : Measure α) (f g : α → ℝ) (c : ℝ) :
    acceptedLaw μ f g c = ((trialLaw μ g)[|acceptSet f g c]).fst :=
  (rfl)

/-- The accepted law is a probability measure as soon as the trial law gives the acceptance
event positive, finite measure. -/
theorem isProbabilityMeasure_acceptedLaw {μ : Measure α} {f g : α → ℝ} {c : ℝ}
    (h₀ : trialLaw μ g (acceptSet f g c) ≠ 0) (hfin : trialLaw μ g (acceptSet f g c) ≠ ∞) :
    IsProbabilityMeasure (acceptedLaw μ f g c) := by
  have := cond_isProbabilityMeasure_of_finite h₀ hfin
  rw [acceptedLaw_def]
  infer_instance

variable {μ : Measure α} {f g : α → ℝ} {c : ℝ}

/-- **The accepted part of a trial.** The trials that are accepted, projected to their proposal,
form the measure `μ` with density `min f (c * g) / c`, read as `0` where it is negative. No bound
and no sign hypothesis on `f` or `g` is needed. -/
theorem fst_restrict_trialLaw_acceptSet (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) :
    ((trialLaw μ g).restrict (acceptSet f g c)).fst =
      μ.withDensity fun x => ENNReal.ofReal (min (f x) (c * g x) / c) := by
  have hratio : Measurable fun x => f x / (c * g x) := hf.div (hg.const_mul c)
  rw [trialLaw_def, acceptSet_def,
    Measure.fst_restrict_setOf_le_prod_uniformMeasure_zero_one
      (a := fun x => f x / (c * g x)) _ hratio,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  -- The proposal density times the probability of acceptance is `min f (c * g) / c`.
  rw [Pi.mul_apply]
  rcases le_or_gt (g x) 0 with hgx | hgx
  · rw [ENNReal.ofReal_of_nonpos hgx, zero_mul, ENNReal.ofReal_of_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg
      ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hc.le hgx)) hc.le
  · have hacc : g x * (f x / (c * g x)) = f x / c := by field_simp
    have hcap : g x * 1 = c * g x / c := by field_simp
    rw [← ENNReal.ofReal_mul hgx.le, mul_min_of_nonneg _ _ hgx.le, hacc, hcap,
      min_div_div_right hc.le]

/-- **The rejected part of a trial.** The trials that are rejected, projected to their proposal,
form the measure `μ` with density `min (g - f / c) g`, read as `0` where it is negative: the
proposal density `g` less the accepted density `max (f / c) 0` of
`fst_restrict_trialLaw_acceptSet`, where that is at most `g`. No bound and no sign hypothesis on
`f` or `g` is needed. -/
theorem fst_restrict_trialLaw_acceptSet_compl (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) :
    ((trialLaw μ g).restrict (acceptSet f g c)ᶜ).fst =
      μ.withDensity fun x => ENNReal.ofReal (min (g x - f x / c) (g x)) := by
  rw [trialLaw_def, compl_acceptSet,
    Measure.fst_restrict_setOf_lt_prod_uniformMeasure_zero_one
      (a := fun x => f x / (c * g x)) _ (hf.div (hg.const_mul c)),
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  -- The proposal density times the probability of rejection is `min (g - f / c) g`.
  rw [Pi.mul_apply]
  rcases le_or_gt (g x) 0 with hgx | hgx
  · rw [ENNReal.ofReal_of_nonpos hgx, zero_mul,
      ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans hgx)]
  · have hrej : g x * (1 - f x / (c * g x)) = g x - f x / c := by field_simp
    rw [← ENNReal.ofReal_mul hgx.le, mul_min_of_nonneg _ _ hgx.le, hrej, mul_one]

/-- The trial law's measure of the acceptance event is `∫⁻ min f (c * g) / c`; it is the
**acceptance probability** when the proposal law is a probability measure. -/
theorem trialLaw_acceptSet (hc : 0 < c) (hf : Measurable f) (hg : Measurable g) :
    trialLaw μ g (acceptSet f g c) =
      (∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ) / ENNReal.ofReal c := by
  have h := congrArg (· Set.univ) (fst_restrict_trialLaw_acceptSet (μ := μ) hc hf hg)
  simp only [Measure.fst_univ, Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  rw [h, ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (by simpa using hc)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.div_eq_inv_mul]

/-- **The law of acceptance–rejection.** The accepted variate has the law `min f (c * g)`, read as
`0` where it is negative, normalised against `μ`, whatever the relation between `f` and `c * g`.
-/
theorem acceptedLaw_eq_smul_withDensity_min (hc : 0 < c) (hf : Measurable f) (hg : Measurable g) :
    acceptedLaw μ f g c = (∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ)⁻¹ •
      μ.withDensity fun x => ENNReal.ofReal (min (f x) (c * g x)) := by
  have hC₀ : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hden : (fun x => ENNReal.ofReal (min (f x) (c * g x) / c)) =
      (ENNReal.ofReal c)⁻¹ • fun x => ENNReal.ofReal (min (f x) (c * g x)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hc, ENNReal.div_eq_inv_mul]
  -- Normalising by the accepted mass `M / c` undoes the factor `1 / c` in the density.
  have hscalar : ((∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ) / ENNReal.ofReal c)⁻¹ *
      (ENNReal.ofReal c)⁻¹ = (∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ)⁻¹ := by
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hC₀), div_eq_mul_inv, mul_comm,
      ← mul_assoc, ENNReal.inv_mul_cancel hC₀ ENNReal.ofReal_ne_top, one_mul]
  rw [acceptedLaw_def, ProbabilityTheory.cond, Measure.fst_smul,
    fst_restrict_trialLaw_acceptSet hc hf hg, trialLaw_acceptSet hc hf hg, hden,
    withDensity_smul _ (by fun_prop), smul_smul, hscalar]

/-- Where the target `f` is majorised by `h` almost everywhere, clipping it at `h` changes its
density only on a null set. The acceptance–rejection results below consume the case
`h = c * g`. -/
theorem ofReal_min_ae_eq_of_ae_le {h : α → ℝ} (hle : ∀ᵐ x ∂μ, f x ≤ h x) :
    (fun x => ENNReal.ofReal (min (f x) (h x))) =ᵐ[μ] fun x => ENNReal.ofReal (f x) :=
  hle.mono fun x hx => by simp only [min_eq_left hx]

/-- **Acceptance–rejection has the right law.** When `f ≤ c * g` almost everywhere, the accepted
variate has the law `f` normalised against `μ`, with negative values of `f` read as `0`. -/
theorem acceptedLaw_eq_smul_withDensity_of_ae_le (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (hle : ∀ᵐ x ∂μ, f x ≤ c * g x) :
    acceptedLaw μ f g c = (∫⁻ x, ENNReal.ofReal (f x) ∂μ)⁻¹ •
      μ.withDensity fun x => ENNReal.ofReal (f x) := by
  rw [acceptedLaw_eq_smul_withDensity_min hc hf hg,
    lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le hle),
    withDensity_congr_ae (ofReal_min_ae_eq_of_ae_le hle)]

/-- The trial law's measure of the acceptance event, as a real number, is
`(∫⁻ min f (c * g)).toReal / c`, whatever the relation between `f` and `c * g`. -/
theorem measureReal_trialLaw_acceptSet (hc : 0 < c) (hf : Measurable f) (hg : Measurable g) :
    (trialLaw μ g).real (acceptSet f g c) =
      (∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ).toReal / c := by
  rw [measureReal_def, trialLaw_acceptSet hc hf hg, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hc.le]

/-- When `f ≤ c * g` almost everywhere, the trial law's measure of the acceptance event is
`∫⁻ f / c`. -/
theorem trialLaw_acceptSet_of_ae_le (hc : 0 < c) (hf : Measurable f) (hg : Measurable g)
    (hle : ∀ᵐ x ∂μ, f x ≤ c * g x) :
    trialLaw μ g (acceptSet f g c) = (∫⁻ x, ENNReal.ofReal (f x) ∂μ) / ENNReal.ofReal c := by
  rw [trialLaw_acceptSet hc hf hg]
  congr 1
  exact lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le hle)

/-- The acceptance event of a trial has nonzero measure when the clipped target has nonzero
mass. -/
theorem trialLaw_acceptSet_ne_zero (hc : 0 < c) (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ ≠ 0) :
    trialLaw μ g (acceptSet f g c) ≠ 0 := by
  rw [trialLaw_acceptSet hc hf hg]
  exact ENNReal.div_ne_zero.2 ⟨h₀, ENNReal.ofReal_ne_top⟩

/-- When the clipped target `min f (c * g)` has positive, finite mass, the accepted law is a
probability measure, whatever the relation between `f` and `c * g`. -/
theorem isProbabilityMeasure_acceptedLaw_of_lintegral_min (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (h₀ : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ ≠ 0)
    (hfin : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ ≠ ∞) :
    IsProbabilityMeasure (acceptedLaw μ f g c) := by
  refine isProbabilityMeasure_acceptedLaw (trialLaw_acceptSet_ne_zero hc hf hg h₀) ?_
  rw [trialLaw_acceptSet hc hf hg]
  exact ENNReal.div_ne_top hfin (by simpa using hc)

/-- When `f ≤ c * g` almost everywhere and the target has positive, finite mass, the accepted
law is a probability measure. -/
theorem isProbabilityMeasure_acceptedLaw_of_ae_le (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (hle : ∀ᵐ x ∂μ, f x ≤ c * g x)
    (h₀ : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ 0) (hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞) :
    IsProbabilityMeasure (acceptedLaw μ f g c) := by
  have h : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
    lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le hle)
  exact isProbabilityMeasure_acceptedLaw_of_lintegral_min hc hf hg (by rw [h]; exact h₀)
    (by rw [h]; exact hfin)

/-- For an integrable, almost everywhere non-negative target dominated almost everywhere by
`c * g`, the trial law's measure of the acceptance event is `(∫ f) / c`. -/
theorem measureReal_trialLaw_acceptSet_of_ae_le (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (hle : ∀ᵐ x ∂μ, f x ≤ c * g x) (hf₀ : 0 ≤ᵐ[μ] f)
    (hfi : Integrable f μ) :
    (trialLaw μ g).real (acceptSet f g c) = (∫ x, f x ∂μ) / c := by
  rw [measureReal_def, trialLaw_acceptSet_of_ae_le hc hf hg hle,
    ← ofReal_integral_eq_lintegral_ofReal hfi hf₀, ← ENNReal.ofReal_div_of_pos hc,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae hf₀) hc.le)]

/-- **The silent bias.** Let the target `f` have finite mass `∫⁻ f`. Suppose the bound
`f ≤ c * g` fails on a set of positive measure where `f` is positive, and holds on a set of
positive measure where `f` is positive. Then the accepted law is not `f` normalised (negative
values of `f` read as `0`). No sign hypothesis on the proposal `g` is needed.

Both set hypotheses are needed. Without the first, `ENNReal.ofReal (min (f x) (c * g x))` and
`ENNReal.ofReal (f x)` agree almost everywhere: where `f` is positive the bound holds almost
everywhere, and elsewhere both are `0`. The two laws then coincide. Without the second, take
`f = 2 * g` and `c = 1`: the bound fails wherever `g` is positive, yet every proposal is accepted
and the accepted law is `g` normalised, which is `f` normalised. -/
theorem acceptedLaw_ne_smul_withDensity_of_measure_lt_ne_zero_of_measure_le_ne_zero (hc : 0 < c)
    (hf : Measurable f) (hg : Measurable g) (hfi : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞)
    (hviol : μ {x | c * g x < f x ∧ 0 < f x} ≠ 0) (hresp : μ {x | 0 < f x ∧ f x ≤ c * g x} ≠ 0) :
    acceptedLaw μ f g c ≠ (∫⁻ x, ENNReal.ofReal (f x) ∂μ)⁻¹ •
      μ.withDensity fun x => ENNReal.ofReal (f x) := by
  set S := {x | 0 < f x ∧ f x ≤ c * g x}
  have hmF : ∀ x, ENNReal.ofReal (min (f x) (c * g x)) ≤ ENNReal.ofReal (f x) :=
    fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_le hf (hg.const_mul c))
  -- The target mass on the set where the bound holds is positive and finite.
  have hX₀ : ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ ≠ 0 := by
    rw [Ne, setLIntegral_eq_zero_iff hS (by fun_prop)]
    refine fun h => hresp (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [h] with x hx hxS
    exact (ENNReal.ofReal_pos.mpr hxS.1).ne' (hx hxS)
  have hXfin : ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hfi (setLIntegral_le_lintegral _ _)
  -- On the violation set, where `c * g < f` and `0 < f`, the thinned density `min f (c * g)` is
  -- strictly below `f`.
  have hlt : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ < ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (by fun_prop)
      (ne_top_of_le_ne_top hfi (lintegral_mono hmF)) (ae_of_all _ hmF) hviol
      (ae_of_all _ fun x hxV => ?_)
    rw [min_eq_right hxV.1.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hxV.2).mpr hxV.1
  intro h
  rw [acceptedLaw_eq_smul_withDensity_min hc hf hg] at h
  -- Evaluating both sides on the set where the bound holds forces the two masses to agree.
  have hS_eq := congrArg (· S) h
  simp only [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hS] at hS_eq
  have hSm : ∫⁻ x in S, ENNReal.ofReal (min (f x) (c * g x)) ∂μ =
      ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ :=
    setLIntegral_congr_fun hS fun x hx => by rw [min_eq_left hx.2]
  rw [hSm] at hS_eq
  have hinv := (ENNReal.mul_left_inj hX₀ hXfin).mp hS_eq
  exact hlt.ne (inv_injective hinv)

/-! ### Running the algorithm

Running acceptance–rejection draws independent trials `ω 0, ω 1, …` from `trialLaw μ g`, the
coordinates of `Measure.infinitePi fun _ : ℕ => trialLaw μ g`, and stops at the first trial in
`acceptSet f g c`. The number of rejected trials is
`(Function.hittingAfter ω (acceptSet f g c) 0).untopA`, and the output is the proposal of the
first accepted trial. The results below give their laws for a normalised proposal, that is,
when the trial law `trialLaw μ g` is a probability measure (as it is whenever the proposal law
`μ.withDensity g` is one, by `isProbabilityMeasure_trialLaw`); the general
statements about first successes are in `EpsilonEridani.Mathematics.Probability.FirstSuccess`,
which also shows that the number of rejections is independent of the accepted trial
(`EpsilonEridani.indepFun_untopA_hittingAfter_apply`). -/

section Run

variable [IsProbabilityMeasure (trialLaw μ g)]

/-- **The number of rejections is geometric.** For a normalised proposal, the number of trials
the algorithm rejects before its first acceptance has the geometric law with success probability
`p = (∫⁻ min f (c * g)).toReal / c`, the acceptance probability, here assumed nonzero. No bound
hypothesis is needed. -/
theorem hasLaw_untopA_hittingAfter_acceptSet (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) {p : unitInterval}
    (hp : (∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ).toReal / c = p) (hp0 : p ≠ 0) :
    HasLaw (fun ω : ℕ → α × ℝ => (Function.hittingAfter ω (acceptSet f g c) 0).untopA)
      (geometricMeasure p) (Measure.infinitePi fun _ : ℕ => trialLaw μ g) :=
  hasLaw_untopA_hittingAfter (measurableSet_acceptSet c hf hg)
    ((measureReal_trialLaw_acceptSet hc hf hg).trans hp) hp0

/-- When `f ≤ c * g` almost everywhere, the number of rejections before the first acceptance has
the geometric law with success probability `p = (∫⁻ f).toReal / c`, here assumed nonzero. -/
theorem hasLaw_untopA_hittingAfter_acceptSet_of_ae_le (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (hle : ∀ᵐ x ∂μ, f x ≤ c * g x) {p : unitInterval}
    (hp : (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal / c = p) (hp0 : p ≠ 0) :
    HasLaw (fun ω : ℕ → α × ℝ => (Function.hittingAfter ω (acceptSet f g c) 0).untopA)
      (geometricMeasure p) (Measure.infinitePi fun _ : ℕ => trialLaw μ g) :=
  hasLaw_untopA_hittingAfter_acceptSet hc hf hg
    (by rw [lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le hle), hp]) hp0

/-- **The algorithm outputs the accepted law.** For a normalised proposal, the proposal of the
first trial the algorithm accepts has the law `acceptedLaw μ f g c`, provided the clipped target
`min f (c * g)` has nonzero mass. This identifies the conditioned law `acceptedLaw` with the law of
what the algorithm returns. -/
theorem hasLaw_fst_apply_untopA_hittingAfter_acceptSet (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (h₀ : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ ≠ 0) :
    HasLaw (fun ω : ℕ → α × ℝ => (ω (Function.hittingAfter ω (acceptSet f g c) 0).untopA).1)
      (acceptedLaw μ f g c) (Measure.infinitePi fun _ : ℕ => trialLaw μ g) := by
  rw [acceptedLaw_def, Measure.fst]
  exact HasLaw.comp (hX := hasLaw_apply_untopA_hittingAfter (measurableSet_acceptSet c hf hg)
    (trialLaw_acceptSet_ne_zero hc hf hg h₀)) (hasLaw_map measurable_fst.aemeasurable)

/-- **The output law does not depend on the bound.** For a normalised proposal and
`f ≤ c * g` almost everywhere, the proposal of the first trial the algorithm accepts has the law
`f` normalised, provided the target has nonzero mass. -/
theorem hasLaw_fst_apply_untopA_hittingAfter_acceptSet_of_ae_le (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (hle : ∀ᵐ x ∂μ, f x ≤ c * g x) (h₀ : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ 0) :
    HasLaw (fun ω : ℕ → α × ℝ => (ω (Function.hittingAfter ω (acceptSet f g c) 0).untopA).1)
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ)⁻¹ • μ.withDensity fun x => ENNReal.ofReal (f x))
      (Measure.infinitePi fun _ : ℕ => trialLaw μ g) := by
  rw [← acceptedLaw_eq_smul_withDensity_of_ae_le hc hf hg hle]
  exact hasLaw_fst_apply_untopA_hittingAfter_acceptSet hc hf hg
    (by rwa [lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le hle)])

/-- **The expected number of trials.** For a normalised proposal, the expected number of trials
up to and including the first acceptance is `c / (∫⁻ min f (c * g)).toReal`, provided the clipped
target has nonzero mass. -/
theorem integral_untopA_hittingAfter_acceptSet_add_one (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (h₀ : ∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ ≠ 0) :
    ∫ ω, (((Function.hittingAfter ω (acceptSet f g c) 0).untopA : ℕ) + 1 : ℝ)
        ∂Measure.infinitePi (fun _ : ℕ => trialLaw μ g) =
      c / (∫⁻ x, ENNReal.ofReal (min (f x) (c * g x)) ∂μ).toReal := by
  rw [integral_untopA_hittingAfter_add_one (measurableSet_acceptSet c hf hg)
    (trialLaw_acceptSet_ne_zero hc hf hg h₀), measureReal_trialLaw_acceptSet hc hf hg, inv_div]

/-- **A looser bound costs proportionally more trials.** When `f ≤ c * g` almost everywhere, the
expected number of trials up to and including the first acceptance is `c / (∫⁻ f).toReal`,
provided the target has nonzero mass; by `hasLaw_fst_apply_untopA_hittingAfter_acceptSet_of_ae_le`
the output law does not depend on `c`. -/
theorem integral_untopA_hittingAfter_acceptSet_add_one_of_ae_le (hc : 0 < c) (hf : Measurable f)
    (hg : Measurable g) (hle : ∀ᵐ x ∂μ, f x ≤ c * g x) (h₀ : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ 0) :
    ∫ ω, (((Function.hittingAfter ω (acceptSet f g c) 0).untopA : ℕ) + 1 : ℝ)
        ∂Measure.infinitePi (fun _ : ℕ => trialLaw μ g) =
      c / (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  have h := lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le hle)
  rw [integral_untopA_hittingAfter_acceptSet_add_one hc hf hg (by rwa [h]), h]

end Run

/-- The function `(1 + z ^ 2) / 2` is bounded by `1 * 1` almost everywhere for the standard
uniform law. It is the bound hypothesis `f ≤ c * g` of the acceptance–rejection example below,
with constant proposal `g = 1` and bound `c = 1`, stated in the shape those results consume. -/
theorem ae_one_add_sq_div_two_le_one_mul_one_uniformMeasure_zero_one :
    ∀ᵐ z ∂uniformMeasure 0 1, (1 + z ^ 2) / 2 ≤ 1 * 1 := by
  filter_upwards [ae_mem_Ioc_uniformMeasure] with z hz
  nlinarith [hz.1, hz.2]

/-- The function `(1 + z ^ 2) / 2` has integral `2 / 3` over `[0, 1]`. It is the target of the
acceptance–rejection example below, and its integral is that example's acceptance
probability. -/
theorem lintegral_ofReal_one_add_sq_div_two_uniformMeasure_zero_one :
    ∫⁻ z, ENNReal.ofReal ((1 + z ^ 2) / 2) ∂uniformMeasure 0 1 = ENNReal.ofReal (2 / 3) := by
  have hcont : Continuous fun z : ℝ => (1 + z ^ 2) / 2 := by fun_prop
  rw [hcont.continuousOn.lintegral_ofReal_uniformMeasure zero_le_one fun z _ => by positivity,
    sub_zero, div_one]
  norm_num [intervalIntegral.integral_div, integral_pow]

/-- The clipped function `min (2 * z) (3 / 2)` has integral `15 / 16` over `[0, 1]`. It is the
clipped target of the acceptance–rejection example below whose bound is too small. -/
theorem lintegral_ofReal_min_two_mul_three_div_two_uniformMeasure_zero_one :
    ∫⁻ z, ENNReal.ofReal (min (2 * z) (3 / 2)) ∂uniformMeasure 0 1 = ENNReal.ofReal (15 / 16) := by
  have hcont : Continuous fun z : ℝ => min (2 * z) (3 / 2) := by fun_prop
  rw [hcont.continuousOn.lintegral_ofReal_uniformMeasure zero_le_one
    fun x hx => le_min (by linarith [hx.1]) (by norm_num), sub_zero, div_one]
  -- Split `[0, 1]` at the crossing point `3 / 4`, where `2 * z` meets the bound.
  have hlo : ∫ z in (0 : ℝ)..3 / 4, min (2 * z) (3 / 2) = ∫ z in (0 : ℝ)..3 / 4, 2 * z :=
    intervalIntegral.integral_congr fun z hz => by
      rw [Set.uIcc_of_le (by norm_num)] at hz
      exact min_eq_left (by linarith [hz.2])
  have hhi : ∫ z in (3 / 4 : ℝ)..1, min (2 * z) (3 / 2) = ∫ _ in (3 / 4 : ℝ)..1, (3 / 2 : ℝ) :=
    intervalIntegral.integral_congr fun z hz => by
      rw [Set.uIcc_of_le (by norm_num)] at hz
      exact min_eq_right (by linarith [hz.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hlo, hhi,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num

/-- The function `2 * z` has integral `1` over `[0, 1]`. It is the target of the
acceptance–rejection example below whose bound is too small, and its integral is the
normalising constant of the law that example fails to produce. -/
theorem lintegral_ofReal_two_mul_uniformMeasure_zero_one :
    ∫⁻ z, ENNReal.ofReal (2 * z) ∂uniformMeasure 0 1 = 1 := by
  have hcont : Continuous fun z : ℝ => 2 * z := by fun_prop
  rw [hcont.continuousOn.lintegral_ofReal_uniformMeasure zero_le_one
    fun x hx => by linarith [hx.1], sub_zero, div_one, intervalIntegral.integral_const_mul,
    integral_id]
  norm_num

/-- A uniform proposal on `[0, 1]` with the constant bound `1` accepts the target
`(1 + z ^ 2) / 2` with probability `2 / 3`, its integral over the interval. The target is the
ratio of the quark splitting kernel `(1 + z ^ 2) / (1 - z)` to its overestimate `2 / (1 - z)`. -/
theorem measureReal_trialLaw_acceptSet_one_add_sq_div_two :
    (trialLaw (uniformMeasure 0 1) fun _ => 1).real
      (acceptSet (fun z => (1 + z ^ 2) / 2) (fun _ => 1) 1) = 2 / 3 := by
  rw [measureReal_trialLaw_acceptSet one_pos (by fun_prop) measurable_const,
    lintegral_congr_ae (ofReal_min_ae_eq_of_ae_le
      ae_one_add_sq_div_two_le_one_mul_one_uniformMeasure_zero_one),
    lintegral_ofReal_one_add_sq_div_two_uniformMeasure_zero_one,
    ENNReal.toReal_ofReal (by norm_num), div_one]

/-- A uniform proposal on `[0, 1]` with the constant bound `1` produces the target
`(1 + z ^ 2) / 2` normalised by its integral `2 / 3`. -/
theorem acceptedLaw_one_add_sq_div_two_eq_smul_withDensity :
    acceptedLaw (uniformMeasure 0 1) (fun z => (1 + z ^ 2) / 2) (fun _ => 1) 1 =
      (ENNReal.ofReal (2 / 3))⁻¹ •
        (uniformMeasure 0 1).withDensity fun z => ENNReal.ofReal ((1 + z ^ 2) / 2) := by
  rw [acceptedLaw_eq_smul_withDensity_of_ae_le one_pos (by fun_prop) measurable_const
    ae_one_add_sq_div_two_le_one_mul_one_uniformMeasure_zero_one,
    lintegral_ofReal_one_add_sq_div_two_uniformMeasure_zero_one]

/-- The accepted law of the `(1 + z ^ 2) / 2` example is a probability measure: the target's
mass `2 / 3` is positive and finite. -/
instance isProbabilityMeasure_acceptedLaw_one_add_sq_div_two :
    IsProbabilityMeasure (acceptedLaw (uniformMeasure 0 1) (fun z => (1 + z ^ 2) / 2)
      (fun _ => 1) 1) :=
  isProbabilityMeasure_acceptedLaw_of_ae_le one_pos (by fun_prop) measurable_const
    ae_one_add_sq_div_two_le_one_mul_one_uniformMeasure_zero_one
    (by norm_num [lintegral_ofReal_one_add_sq_div_two_uniformMeasure_zero_one])
    (by simp [lintegral_ofReal_one_add_sq_div_two_uniformMeasure_zero_one])

/-- **A bound that is too small.** Sampling the target `2 * z` on `[0, 1]` from a uniform
proposal against the bound `3 / 2`, which `2 * z` exceeds above `z = 3 / 4`, produces the
clipped target `min (2 * z) (3 / 2)` normalised by its integral `15 / 16`. -/
theorem acceptedLaw_two_mul_bound_three_div_two_eq_smul_withDensity_min :
    acceptedLaw (uniformMeasure 0 1) (fun z => 2 * z) (fun _ => 1) (3 / 2) =
      (ENNReal.ofReal (15 / 16))⁻¹ •
        (uniformMeasure 0 1).withDensity fun z => ENNReal.ofReal (min (2 * z) (3 / 2)) := by
  rw [acceptedLaw_eq_smul_withDensity_min (by norm_num) (by fun_prop) measurable_const]
  simp only [mul_one]
  rw [lintegral_ofReal_min_two_mul_three_div_two_uniformMeasure_zero_one]

/-- Sampling the target `2 * z` on `[0, 1]` from a uniform proposal against the bound `3 / 2`
accepts with probability `5 / 8`: the clipped target's integral `15 / 16` divided by the bound.
-/
theorem measureReal_trialLaw_acceptSet_two_mul_bound_three_div_two :
    (trialLaw (uniformMeasure 0 1) fun _ => 1).real
      (acceptSet (fun z => 2 * z) (fun _ => 1) (3 / 2)) = 5 / 8 := by
  rw [measureReal_trialLaw_acceptSet (by norm_num) (by fun_prop) measurable_const]
  simp only [mul_one]
  rw [lintegral_ofReal_min_two_mul_three_div_two_uniformMeasure_zero_one,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- **The silent bias, realised.** Sampling the target `2 * z` on `[0, 1]` from a uniform
proposal against the bound `3 / 2` does not produce the target's law: the bound fails above
`z = 3 / 4`, so the accepted law is the clipped target `min (2 * z) (3 / 2)` normalised of
`acceptedLaw_two_mul_bound_three_div_two_eq_smul_withDensity_min` instead. The target `2 * z`
itself has mass `1` by `lintegral_ofReal_two_mul_uniformMeasure_zero_one`, so it is already
normalised and its law carries no normalising constant. This is the `2 * z` instance of the
silent bias `acceptedLaw_ne_smul_withDensity_of_measure_lt_ne_zero_of_measure_le_ne_zero`:
the bound fails on `Set.Ioi (3 / 4)` and holds on `Set.Ioc 0 (3 / 4)`, with the target
positive on both. -/
theorem acceptedLaw_two_mul_bound_three_div_two_ne_withDensity :
    acceptedLaw (uniformMeasure 0 1) (fun z => 2 * z) (fun _ => 1) (3 / 2) ≠
      (uniformMeasure 0 1).withDensity fun z => ENNReal.ofReal (2 * z) := by
  -- The silent bias gives the target normalised; the target's mass is `1`, so that law is the
  -- target's density itself.
  have key : acceptedLaw (uniformMeasure 0 1) (fun z => 2 * z) (fun _ => 1) (3 / 2) ≠
      (∫⁻ z, ENNReal.ofReal (2 * z) ∂uniformMeasure 0 1)⁻¹ •
        (uniformMeasure 0 1).withDensity fun z => ENNReal.ofReal (2 * z) := by
    refine acceptedLaw_ne_smul_withDensity_of_measure_lt_ne_zero_of_measure_le_ne_zero
      (by norm_num) (by fun_prop) measurable_const ?_ ?_ ?_
    · -- The target has finite mass against the standard uniform law.
      rw [lintegral_ofReal_two_mul_uniformMeasure_zero_one]
      exact ENNReal.one_ne_top
    · -- The bound fails on `Set.Ioc (3 / 4) 1`, of uniform measure `1 / 4`: that interval lies in
      -- the violation set, where the target `2 * z` is positive.
      exact uniformMeasure_ne_zero_of_Ioc_subset (c := 3 / 4) (d := 1) (by norm_num) fun _ hx =>
        ⟨by linarith [hx.1], by linarith [hx.1]⟩
    · -- The bound holds on `Set.Ioc 0 (3 / 4)`, of uniform measure `3 / 4`, where the target
      -- `2 * z` is positive.
      exact uniformMeasure_ne_zero_of_Ioc_subset (c := 0) (d := 3 / 4) (by norm_num) fun _ hx =>
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rwa [lintegral_ofReal_two_mul_uniformMeasure_zero_one, inv_one, one_smul] at key

/-- The accepted law of the bound-that-is-too-small example is a probability measure: the
clipped target has mass `15 / 16`, positive and finite. The bound failing above `z = 3 / 4`
changes the law, not the fact that it is a probability measure. -/
instance isProbabilityMeasure_acceptedLaw_two_mul_bound_three_div_two :
    IsProbabilityMeasure (acceptedLaw (uniformMeasure 0 1) (fun z => 2 * z) (fun _ => 1)
      (3 / 2)) :=
  isProbabilityMeasure_acceptedLaw_of_lintegral_min (by norm_num) (by fun_prop) measurable_const
    (by
      simp only [mul_one, lintegral_ofReal_min_two_mul_three_div_two_uniformMeasure_zero_one]
      norm_num)
    (by simp only [mul_one, lintegral_ofReal_min_two_mul_three_div_two_uniformMeasure_zero_one,
      ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true])

end AcceptReject

end EpsilonEridani
