/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.Field.Basic
public import EpsilonEridani.Mathematics.Algebra.Order.BigOperators.Group.Finset
public import EpsilonEridani.Mathematics.Algebra.Order.Ring.PosPart
public import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions
public import EpsilonEridani.Mathematics.Probability.Moments.Variance
public import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# The effective sample size of a weighted sample and the price of negative weights

An event generator produces a *weighted* sample: a finite family of events `i : ι`, each with a
real weight `w i` that may be negative. This file defines the two numbers that summarise how much
statistical power such a sample carries, and proves the relations between them. Throughout,
`N = Fintype.card ι` is the number of events.

* `WeightedSample.effectiveSampleSize w := (∑ w)² / ∑ w²`, Kish's effective sample size. When
  the weights do not sum to zero, it is the number of unweighted events that would give the same
  precision for independent observables of a common variance, with the weights held fixed.
  `EpsilonEridani.ProbabilityTheory.variance_centerMass` computes the variance of the
  weighted mean `univ.centerMass w O = (∑ w O) / ∑ w` of independent observable values `O i`.
  That variance is at most `σ² / effectiveSampleSize w` when every `O i` has variance at most `σ²`
  (`variance_centerMass_le_div_effectiveSampleSize`), and equal to it for a common variance `σ²`
  (`variance_centerMass_eq_div_effectiveSampleSize`); an unweighted mean of `N` values has
  `σ² / N`. The effective sample size never exceeds `N` (`effectiveSampleSize_le_card`), and
  vanishes exactly when the weights sum to zero (`effectiveSampleSize_eq_zero_iff`).
* `WeightedSample.negativeFraction w := (∑ w⁻) / ∑ |w|`, with `w⁻` the negative part, is the
  magnitude-weighted fraction `ε` of negative weight. The sum of the weights is `(1 - 2ε) ∑ |w|`
  (`sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs`), so the effective sample size is
  `(1 - 2ε)²` times that of the magnitudes `|w|`
  (`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs`).

The price of negative weights follows. For any weights the effective sample size is at most
`(1 - 2ε)² N` (`effectiveSampleSize_le_one_sub_two_mul_negativeFraction_sq_mul_card`). For
weights of a common non-zero magnitude, in particular unit weights `±1`, it is exactly
`(1 - 2ε)² N` (`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card_of_abs_eq`),
with `ε` then the plain fraction of negative events (`negativeFraction_of_abs_eq`). So, for
independent observables of a common variance and with the weights held fixed
(`variance_centerMass_eq_div_effectiveSampleSize`), a sample with a fraction `ε` of negative
weights needs at least `(1 - 2ε)⁻²` times as many events as an unweighted one for the same
precision, exactly that factor for weights of a common magnitude: for
`ε = 1/10` (`negativeFraction_one_neg_nine_pos`), the factor `25/16 = 1.5625`
(`card_div_effectiveSampleSize_one_neg_nine_pos`).

The same identities hold for a law `W` of weights in place of a finite sample. Its
effective-sample-size fraction `WeightedSample.effectiveSampleSizeFraction W := (∫ x)² / ∫ x²` is
the moment ratio `(E w)² / E w²`, at most `1` for a probability law
(`effectiveSampleSizeFraction_le_one`). Its negative mass fraction
`WeightedSample.negativeMassFraction W := (∫ x⁻) / ∫ |x|` is the share of the total magnitude
carried by negative weights. For the empirical law of a sample they are
`effectiveSampleSize w / N` (`effectiveSampleSizeFraction_empiricalFiniteMeasure`) and
`negativeFraction w` (`negativeMassFraction_empiricalFiniteMeasure`). The mean weight is `(1 - 2ε)`
times the mean magnitude (`integral_eq_one_sub_two_mul_negativeMassFraction_mul_integral_abs`).
So for a probability law the fraction is at most `(1 - 2ε)²`
(`effectiveSampleSizeFraction_le_one_sub_two_mul_negativeMassFraction_sq`), and for weights of a
common non-zero magnitude it equals `(1 - 2ε)²`
(`effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_of_abs_eq`), with `ε`
then the probability of a negative weight (`negativeMassFraction_of_abs_eq`). Reading the
fraction as the precision per event of a sample with weights *drawn* from `W` is the standard
interpretation, not proved here.

## References

* L. Kish, *Survey Sampling*, Wiley (1965), §11.7, for the effective sample size.
* A. B. Owen, *Monte Carlo theory, methods and examples* (2013), §9.3, for the effective sample
  size of an importance sample and its interpretation through the variance of a weighted mean.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open EpsilonEridani.ProbabilityTheory (variance_centerMass)

namespace EpsilonEridani.WeightedSample

variable {ι : Type*} [Fintype ι] (w : ι → ℝ)

/-! ### The effective sample size -/

/-- **Kish's effective sample size** `(∑ w)² / ∑ w²` of the weights `w i` of a weighted sample.
When the weights do not sum to zero, it is the number of unweighted events with the same
statistical precision as the weighted sample, for independent observables of a common variance
and with the weights held fixed (`variance_centerMass_eq_div_effectiveSampleSize`),
and it equals the number of events for an unweighted sample (`effectiveSampleSize_const`). It is
`0` exactly when the weights sum to zero (`effectiveSampleSize_eq_zero_iff`). -/
def effectiveSampleSize : ℝ := (∑ i, w i) ^ 2 / ∑ i, w i ^ 2

/-- `effectiveSampleSize w` unfolds to `(∑ w)² / ∑ w²`. -/
theorem effectiveSampleSize_def :
    effectiveSampleSize w = (∑ i, w i) ^ 2 / ∑ i, w i ^ 2 := (rfl)

/-- The effective sample size is non-negative. -/
theorem effectiveSampleSize_nonneg : 0 ≤ effectiveSampleSize w :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The effective sample size vanishes exactly when the weights sum to zero. -/
@[simp]
theorem effectiveSampleSize_eq_zero_iff : effectiveSampleSize w = 0 ↔ ∑ i, w i = 0 := by
  rw [effectiveSampleSize_def, div_eq_zero_iff, sq_eq_zero_iff]
  refine ⟨fun h => h.elim id fun h0 => ?_, Or.inl⟩
  -- A vanishing sum of squares forces every weight, hence their sum, to vanish.
  have hw (i : ι) : w i = 0 :=
    sq_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 h0 i (mem_univ i))
  simp [hw]

/-- The effective sample size is positive exactly when the weights do not sum to zero. -/
@[simp]
theorem effectiveSampleSize_pos_iff : 0 < effectiveSampleSize w ↔ ∑ i, w i ≠ 0 :=
  (effectiveSampleSize_nonneg w).lt_iff_ne'.trans (effectiveSampleSize_eq_zero_iff w).not

/-- Rescaling every weight by the same non-zero factor leaves the effective sample size unchanged:
it depends only on the shape of the weight distribution, not on its normalisation. -/
@[simp]
theorem effectiveSampleSize_const_mul {c : ℝ} (hc : c ≠ 0) :
    effectiveSampleSize (fun i => c * w i) = effectiveSampleSize w := by
  simp only [effectiveSampleSize_def, ← mul_sum, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- An unweighted sample, all of whose weights equal the same non-zero `c`, has effective sample
size equal to its number of events. -/
@[simp]
theorem effectiveSampleSize_const {c : ℝ} (hc : c ≠ 0) :
    effectiveSampleSize (fun _ : ι => c) = Fintype.card ι := by
  simp only [effectiveSampleSize_def, sum_const, card_univ, nsmul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **The effective sample size never exceeds the number of events.** This is the Cauchy–Schwarz
inequality `(∑ w)² ≤ N ∑ w²`. -/
theorem effectiveSampleSize_le_card : effectiveSampleSize w ≤ Fintype.card ι := by
  rcases (sum_nonneg fun i _ => sq_nonneg (w i) : 0 ≤ ∑ i, w i ^ 2).eq_or_lt with h | h
  · rw [effectiveSampleSize_def, ← h, div_zero]
    exact Nat.cast_nonneg _
  · rw [effectiveSampleSize_def, div_le_iff₀ h, ← card_univ]
    exact sq_sum_le_card_mul_sum_sq

/-! ### The fraction of negative weight -/

/-- The **magnitude-weighted negative fraction** `ε = (∑ w⁻) / ∑ |w|` of the weights `w i`, where
`w⁻ = max (-w) 0` is the negative part: the share of the total absolute weight carried by
negative-weight events, whose absolute weight `∑ w⁻ = ∑_{w < 0} |w|`
(`negativeFraction_eq_sum_filter_neg`). For weights of a common
magnitude it is the fraction of negative events (`negativeFraction_of_abs_eq`). For a sample whose
weights are all zero it is `0`. -/
def negativeFraction : ℝ := (∑ i, (w i)⁻) / ∑ i, |w i|

/-- `negativeFraction w` unfolds to `(∑ w⁻) / ∑ |w|`. -/
theorem negativeFraction_def : negativeFraction w = (∑ i, (w i)⁻) / ∑ i, |w i| := (rfl)

/-- The negative fraction is the absolute weight of the negative-weight events over the total
absolute weight. -/
theorem negativeFraction_eq_sum_filter_neg :
    negativeFraction w = (∑ i with w i < 0, |w i|) / ∑ i, |w i| := by
  simp only [negativeFraction_def, negPart_eq_ite_lt_abs, sum_filter]

/-- The negative fraction is non-negative. -/
theorem negativeFraction_nonneg : 0 ≤ negativeFraction w :=
  div_nonneg (sum_nonneg fun _ _ => negPart_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The negative fraction is at most one. -/
theorem negativeFraction_le_one : negativeFraction w ≤ 1 :=
  div_le_one_of_le₀ (sum_negPart_le_sum_abs w univ) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The negative fraction vanishes exactly when no weight is negative. -/
@[simp]
theorem negativeFraction_eq_zero_iff : negativeFraction w = 0 ↔ ∀ i, 0 ≤ w i := by
  have hnum : ∑ i, (w i)⁻ = 0 ↔ ∀ i, 0 ≤ w i := by
    simp [sum_eq_zero_iff_of_nonneg fun i _ => negPart_nonneg (w i)]
  refine ⟨fun h => (div_eq_zero_iff.1 h).elim hnum.1 fun h => fun i => ?_,
    fun h => by rw [negativeFraction_def, hnum.2 h, zero_div]⟩
  -- If the total absolute weight vanishes, every weight is zero.
  simp [abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (w i)).1 h i (mem_univ i))]

/-- Rescaling every weight by the same positive factor leaves the negative fraction unchanged. -/
@[simp]
theorem negativeFraction_const_mul {c : ℝ} (hc : 0 < c) :
    negativeFraction (fun i => c * w i) = negativeFraction w := by
  simp only [negativeFraction_def, abs_mul, abs_of_pos hc, ← mul_sum,
    negPart_mul_of_nonneg_left hc.le]
  exact mul_div_mul_left _ _ hc.ne'

/-- **The sum of the weights is `(1 - 2ε)` times the total absolute weight**, for `ε` the
magnitude-weighted negative fraction. A fraction `ε` of negative weight cancels a fraction `2ε` of
the total, which is the origin of the `(1 - 2ε)²` price of negative weights. -/
theorem sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs :
    ∑ i, w i = (1 - 2 * negativeFraction w) * ∑ i, |w i| := by
  -- If the total absolute weight vanishes, so does the absolute weight of the negative ones.
  have h0 (h : ∑ i, |w i| = 0) : ∑ i, (w i)⁻ = 0 :=
    le_antisymm (h ▸ sum_negPart_le_sum_abs w univ) (sum_nonneg fun _ _ => negPart_nonneg _)
  rw [negativeFraction_def, ← sub_mul_eq_one_sub_mul_div_mul_of_imp 2 h0, mul_sum,
    ← sum_sub_distrib]
  -- Each weight is its magnitude less twice its negative part.
  exact sum_congr rfl fun i _ => by
    linarith [abs_sub_eq_two_nsmul_negPart (w i), two_nsmul (w i)⁻]

/-- For weights of a common magnitude `c` — unit weights `±1` when `c = 1` — the magnitude-weighted
negative fraction is the fraction of negative-weight events. -/
theorem negativeFraction_of_abs_eq {c : ℝ} (hw : ∀ i, |w i| = c) :
    negativeFraction w = #{i | w i < 0} / Fintype.card ι := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- All weights vanish, so there are no negative-weight events.
    have h0 : ({i | w i < 0} : Finset ι) = ∅ :=
      filter_eq_empty_iff.2 fun i _ => by simp [abs_eq_zero.1 (hw i)]
    simp [negativeFraction_def, hw, h0]
  -- A negative weight has negative part `c`, a non-negative one `0`.
  simp [negativeFraction_def, negPart_eq_ite_lt_abs, hw, ← sum_filter, mul_div_mul_right _ _ hc]

/-! ### The price of negative weights -/

/-- **The effective sample size in terms of the negative fraction**: it is `(1 - 2ε)²` times the
effective sample size of the magnitudes `|w i|`. -/
theorem effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs :
    effectiveSampleSize w =
      (1 - 2 * negativeFraction w) ^ 2 * effectiveSampleSize (fun i => |w i|) := by
  simp only [effectiveSampleSize_def, sq_abs]
  rw [sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs, mul_pow, mul_div_assoc]

/-- **The price of negative weights.** A weighted sample of `N` events with magnitude-weighted
negative fraction `ε` has effective sample size at most `(1 - 2ε)² N`. For independent observables
of a common variance, with the weights held fixed
(`variance_centerMass_eq_div_effectiveSampleSize`), it carries the precision of at most
`(1 - 2ε)² N` unweighted events, so at least `(1 - 2ε)⁻²` times as many events are needed
(exactly that many for weights of a common non-zero magnitude,
`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card_of_abs_eq`). -/
theorem effectiveSampleSize_le_one_sub_two_mul_negativeFraction_sq_mul_card :
    effectiveSampleSize w ≤ (1 - 2 * negativeFraction w) ^ 2 * Fintype.card ι := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs]
  exact mul_le_mul_of_nonneg_left (effectiveSampleSize_le_card _) (sq_nonneg _)

/-- **The price of negative weights is exact for weights of a common magnitude.** A sample of `N`
events whose weights all have the same non-zero magnitude `c` — unit weights `±1` when `c = 1` —
and of which a fraction `ε` is negative (`negativeFraction_of_abs_eq`) has effective sample size
exactly `(1 - 2ε)² N`. -/
theorem effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card_of_abs_eq {c : ℝ}
    (hc : c ≠ 0) (hw : ∀ i, |w i| = c) :
    effectiveSampleSize w = (1 - 2 * negativeFraction w) ^ 2 * Fintype.card ι := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs,
    funext hw, effectiveSampleSize_const hc]

/-- **The price of negative weights in terms of the count of negative events.** A sample of `N`
events whose weights all have the same non-zero magnitude `c` — unit weights `±1` when `c = 1` —
has effective sample size exactly `(1 - 2 #{i | w i < 0} / N)² N`. -/
theorem
    effectiveSampleSize_eq_one_sub_two_mul_card_filter_neg_div_card_sq_mul_card_of_abs_eq {c : ℝ}
    (hc : c ≠ 0) (hw : ∀ i, |w i| = c) :
    effectiveSampleSize w =
      (1 - 2 * ((#{i | w i < 0} : ℝ) / Fintype.card ι)) ^ 2 * Fintype.card ι := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card_of_abs_eq w hc hw,
    negativeFraction_of_abs_eq w hw]

/-! ### Example: one negative weight in ten

One event of weight `-1` and nine of weight `1` have negative fraction `1/10` and effective sample
size `(1 - 2/10)² · 10 = 32/5`, so, for independent observables of a common variance
(`variance_centerMass_eq_div_effectiveSampleSize`), `25/16 = 1.5625` times as many such events as
unweighted ones are needed for the same precision. -/

/-- The weights of the example all have magnitude one. -/
private lemma abs_one_neg_nine_pos (i : Fin 10) : |(if i = 0 then -1 else 1 : ℝ)| = 1 := by
  split_ifs <;> simp

/-- One weight `-1` among ten unit weights gives negative fraction `1/10`. -/
theorem negativeFraction_one_neg_nine_pos :
    negativeFraction (fun i : Fin 10 => if i = 0 then -1 else 1) = 1 / 10 := by
  have h0 : ({i | (if i = 0 then -1 else 1 : ℝ) < 0} : Finset (Fin 10)) = {0} := by
    ext i
    by_cases h : i = 0 <;> simp [h]
  rw [negativeFraction_of_abs_eq _ abs_one_neg_nine_pos, h0]
  norm_num

/-- One weight `-1` among ten unit weights gives effective sample size `(1 - 2/10)² · 10 = 32/5`.
-/
theorem effectiveSampleSize_one_neg_nine_pos :
    effectiveSampleSize (fun i : Fin 10 => if i = 0 then -1 else 1) = 32 / 5 := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card_of_abs_eq _ one_ne_zero
    abs_one_neg_nine_pos, negativeFraction_one_neg_nine_pos]
  norm_num

/-- One weight `-1` among ten unit weights needs `25/16 = 1.5625` times as many events as an
unweighted sample for the same precision, for independent observables of a common variance
(`variance_centerMass_eq_div_effectiveSampleSize`). -/
theorem card_div_effectiveSampleSize_one_neg_nine_pos :
    (Fintype.card (Fin 10) : ℝ) / effectiveSampleSize (fun i : Fin 10 => if i = 0 then -1 else 1)
      = 25 / 16 := by
  rw [effectiveSampleSize_one_neg_nine_pos]
  norm_num

/-! ### The effective sample size measures precision -/

/-- **The variance of a weighted mean is at most `σ²` over the effective sample size.** For
pairwise independent square-integrable observable values `O i`, each with variance at most `σ²`,
and fixed weights `w i`, the weighted mean `univ.centerMass w (O · ω) = (∑ w O) / ∑ w` has
variance at most `σ² / effectiveSampleSize w`. When the weights do not sum to zero, an unweighted
mean of `N` such values has variance at most `σ² / N` (`effectiveSampleSize_const`). When they do,
both sides vanish: the weighted mean is `0` by the convention of `Finset.centerMass`. This holds
with the weights held fixed, that is, conditionally on them; for importance weights drawn
together with the events it is only the standard approximation, which is not proved here. -/
theorem variance_centerMass_le_div_effectiveSampleSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {O : ι → Ω → ℝ}
    (hO : ∀ i, MemLp (O i) 2 P) (hindep : Pairwise fun i j => O i ⟂ᵢ[P] O j)
    {σsq : ℝ} (hvar : ∀ i, variance (O i) P ≤ σsq) :
    variance (fun ω => univ.centerMass w fun i => O i ω) P ≤ σsq / effectiveSampleSize w := by
  rw [variance_centerMass univ w (fun i _ => hO i) (hindep.set_pairwise _), effectiveSampleSize_def,
    div_div_eq_mul_div, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (sq_nonneg _)
  rw [mul_comm σsq]
  exact mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)

/-- **The variance of a weighted mean is `σ²` over the effective sample size.** For pairwise
independent square-integrable observable values `O i`, all with variance `σ²`, and fixed weights
`w i`, the weighted mean `univ.centerMass w (O · ω) = (∑ w O) / ∑ w` has variance
`σ² / effectiveSampleSize w`. An unweighted mean of `N` such values has variance `σ² / N`
(`effectiveSampleSize_const`), so when the weights do not sum to zero the weighted sample has the
precision of `effectiveSampleSize w` unweighted events. When they do, both sides vanish: the
weighted mean is `0` by the convention of `Finset.centerMass`. This holds with the weights held
fixed, that is, conditionally on them. -/
theorem variance_centerMass_eq_div_effectiveSampleSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {O : ι → Ω → ℝ}
    (hO : ∀ i, MemLp (O i) 2 P) (hindep : Pairwise fun i j => O i ⟂ᵢ[P] O j)
    {σsq : ℝ} (hvar : ∀ i, variance (O i) P = σsq) :
    variance (fun ω => univ.centerMass w fun i => O i ω) P = σsq / effectiveSampleSize w := by
  rw [variance_centerMass univ w (fun i _ => hO i) (hindep.set_pairwise _), effectiveSampleSize_def,
    div_div_eq_mul_div]
  simp only [hvar, ← sum_mul]
  ring

/-! ### The effective-sample-size fraction of a weight law -/

/-- The **effective-sample-size fraction** `(∫ x)² / ∫ x²` of a measure `W` of weights: for a
probability law, the moment ratio `(E w)² / E w²`, which lies in `[0, 1]`
(`effectiveSampleSizeFraction_le_one`). For the empirical law of a finite sample it is the
effective sample size divided by the number of events
(`effectiveSampleSizeFraction_empiricalFiniteMeasure`). Reading it as the precision per event of
a sample with weights drawn from `W` is the standard interpretation, not proved here. -/
def effectiveSampleSizeFraction (W : Measure ℝ) : ℝ := (∫ x, x ∂W) ^ 2 / ∫ x, x ^ 2 ∂W

/-- `effectiveSampleSizeFraction W` unfolds to `(∫ x)² / ∫ x²`. -/
theorem effectiveSampleSizeFraction_def (W : Measure ℝ) :
    effectiveSampleSizeFraction W = (∫ x, x ∂W) ^ 2 / ∫ x, x ^ 2 ∂W := (rfl)

/-- The effective-sample-size fraction is non-negative. -/
theorem effectiveSampleSizeFraction_nonneg (W : Measure ℝ) : 0 ≤ effectiveSampleSizeFraction W :=
  div_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- For a law of weights with a finite second moment, the effective-sample-size fraction
vanishes exactly when the mean weight does. -/
theorem effectiveSampleSizeFraction_eq_zero_iff {W : Measure ℝ}
    (hint : Integrable (fun x => x ^ 2) W) :
    effectiveSampleSizeFraction W = 0 ↔ ∫ x, x ∂W = 0 := by
  rw [effectiveSampleSizeFraction_def, div_eq_zero_iff, sq_eq_zero_iff]
  refine ⟨fun h => h.elim id fun h0 => ?_, Or.inl⟩
  -- A vanishing second moment forces the weights, hence their mean, to vanish almost surely.
  have hW : ∀ᵐ x ∂W, x = 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x) hint).1 h0).mono fun x hx => by
      simpa using hx
  simp [integral_congr_ae hW]

/-- For a law of weights with a finite second moment, the effective-sample-size fraction is
positive exactly when the mean weight is non-zero. -/
theorem effectiveSampleSizeFraction_pos_iff {W : Measure ℝ}
    (hint : Integrable (fun x => x ^ 2) W) :
    0 < effectiveSampleSizeFraction W ↔ ∫ x, x ∂W ≠ 0 :=
  (effectiveSampleSizeFraction_nonneg W).lt_iff_ne'.trans
    (effectiveSampleSizeFraction_eq_zero_iff hint).not

/-- **The effective-sample-size fraction of a probability law is at most one.** This is the
Cauchy–Schwarz inequality `(E w)² ≤ E w²`, the law-level form of `effectiveSampleSize_le_card`. -/
theorem effectiveSampleSizeFraction_le_one (W : Measure ℝ) [IsProbabilityMeasure W] :
    effectiveSampleSizeFraction W ≤ 1 := by
  by_cases hint : Integrable (fun x : ℝ => x ^ 2) W
  · have hmem : MemLp (fun x : ℝ => x) 2 W :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint
    refine div_le_one_of_le₀ ?_ (integral_nonneg fun _ => sq_nonneg _)
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.norm_integral_sq_le_integral_norm_sq
  · -- Without a second moment, `∫ x² = 0` and the fraction is `0`.
    rw [effectiveSampleSizeFraction_def, integral_undef hint, div_zero]
    exact zero_le_one

/-- The effective-sample-size fraction of the empirical law of a sample of `N` weights is its
effective sample size divided by `N`. -/
theorem effectiveSampleSizeFraction_empiricalFiniteMeasure :
    effectiveSampleSizeFraction (empiricalFiniteMeasure w : Measure ℝ) =
      effectiveSampleSize w / Fintype.card ι := by
  simp only [effectiveSampleSizeFraction_def, effectiveSampleSize_def,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- The effective-sample-size fraction of the law of the magnitudes `|x|` of weights drawn from
`W` is `(∫ |x|)² / ∫ x²`. -/
theorem effectiveSampleSizeFraction_map_abs (W : Measure ℝ) :
    effectiveSampleSizeFraction (W.map fun x => |x|) = (∫ x, |x| ∂W) ^ 2 / ∫ x, x ^ 2 ∂W := by
  rw [effectiveSampleSizeFraction_def,
    integral_map (φ := fun x : ℝ => |x|) (f := fun x => x) (by fun_prop) (by fun_prop),
    integral_map (φ := fun x : ℝ => |x|) (f := fun x => x ^ 2) (by fun_prop) (by fun_prop)]
  simp only [sq_abs]

/-- The **negative mass fraction** `ε = (∫ x⁻) / ∫ |x|` of a measure `W` of weights, where
`x⁻ = max (-x) 0` is the negative part: the share of the total magnitude carried by negative
weights, `∫ x⁻ = ∫_{x < 0} |x|` (`negativeMassFraction_eq_setIntegral_Iio`). It is the
law-level form of the magnitude-weighted negative fraction
(`negativeMassFraction_empiricalFiniteMeasure`). For weights of a common magnitude it is the
probability of a negative weight (`negativeMassFraction_of_abs_eq`). -/
def negativeMassFraction (W : Measure ℝ) : ℝ := (∫ x, x⁻ ∂W) / ∫ x, |x| ∂W

/-- `negativeMassFraction W` unfolds to `(∫ x⁻) / ∫ |x|`. -/
theorem negativeMassFraction_def (W : Measure ℝ) :
    negativeMassFraction W = (∫ x, x⁻ ∂W) / ∫ x, |x| ∂W := (rfl)

/-- The negative mass fraction is the magnitude carried by the negative weights over the total
magnitude. -/
theorem negativeMassFraction_eq_setIntegral_Iio (W : Measure ℝ) :
    negativeMassFraction W = (∫ x in Set.Iio 0, |x| ∂W) / ∫ x, |x| ∂W := by
  rw [negativeMassFraction_def, ← integral_indicator measurableSet_Iio]
  simp only [Set.indicator_apply, Set.mem_Iio, ← negPart_eq_ite_lt_abs]

/-- The negative mass fraction is non-negative. -/
theorem negativeMassFraction_nonneg (W : Measure ℝ) : 0 ≤ negativeMassFraction W :=
  div_nonneg (integral_nonneg fun x => negPart_nonneg x) (integral_nonneg fun x => abs_nonneg x)

/-- The negative mass fraction is at most one. -/
theorem negativeMassFraction_le_one (W : Measure ℝ) : negativeMassFraction W ≤ 1 := by
  by_cases h : Integrable (fun x : ℝ => |x|) W
  · exact div_le_one_of_le₀ (integral_negPart_le_integral_abs h)
      (integral_nonneg fun x => abs_nonneg x)
  · -- Without a first moment, `∫ |x| = 0` and the fraction is `0`.
    rw [negativeMassFraction_def, integral_undef h, div_zero]
    exact zero_le_one

/-- For a law of integrable weights, the negative mass fraction vanishes exactly when the weights
are almost surely non-negative. -/
theorem negativeMassFraction_eq_zero_iff {W : Measure ℝ} (hint : Integrable (fun x => x) W) :
    negativeMassFraction W = 0 ↔ ∀ᵐ x ∂W, 0 ≤ x := by
  have hneg : Integrable (fun x : ℝ => x⁻) W := hint.neg_part
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases div_eq_zero_iff.1 h with h | h
    · exact ((integral_eq_zero_iff_of_nonneg (fun x => negPart_nonneg x) hneg).1 h).mono
        fun x hx => negPart_eq_zero.1 hx
    · exact ((integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hint.abs).1 h).mono
        fun x hx => (abs_eq_zero.1 hx).ge
  · rw [negativeMassFraction_def, integral_congr_ae (g := fun _ => 0) (h.mono fun x hx =>
      negPart_eq_zero.2 hx), integral_zero, zero_div]

/-- The negative mass fraction of the empirical law of a sample is its magnitude-weighted
negative fraction. -/
theorem negativeMassFraction_empiricalFiniteMeasure :
    negativeMassFraction (empiricalFiniteMeasure w : Measure ℝ) = negativeFraction w := by
  simp only [negativeMassFraction_def, negativeFraction_def,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h)
    simp
  · exact mul_div_mul_left _ _ (inv_ne_zero h)

/-- For a probability law of weights of a common magnitude `c`, the negative mass fraction is the
probability of a negative weight. -/
theorem negativeMassFraction_of_abs_eq {W : Measure ℝ} [IsProbabilityMeasure W] {c : ℝ}
    (hW : ∀ᵐ x ∂W, |x| = c) : negativeMassFraction W = W.real (Set.Iio 0) := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- All weights vanish almost surely, so there are almost surely no negative ones.
    have h0 : W (Set.Iio 0) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hW.mono fun x hx => by simp [abs_eq_zero.1 hx])
    simp [negativeMassFraction_def, integral_congr_ae hW, measureReal_def, h0]
  -- A negative weight has negative part `c`, a non-negative one `0`.
  have hneg : (fun x : ℝ => x⁻) =ᵐ[W] (Set.Iio 0).indicator fun _ => c := hW.mono fun x hx => by
    simp only [negPart_eq_ite_lt_abs, Set.indicator_apply, Set.mem_Iio, hx]
  simp [negativeMassFraction_def, integral_congr_ae hneg, integral_congr_ae hW,
    integral_indicator_const _ measurableSet_Iio, hc]

/-- **The mean weight is `(1 - 2ε)` times the mean magnitude**, for `ε` the negative mass
fraction: the law-level form of `sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs`. -/
theorem integral_eq_one_sub_two_mul_negativeMassFraction_mul_integral_abs (W : Measure ℝ) :
    ∫ x, x ∂W = (1 - 2 * negativeMassFraction W) * ∫ x, |x| ∂W := by
  by_cases hint : Integrable (fun x : ℝ => x) W
  · -- If the total magnitude vanishes, so does the negative mass.
    have h0 (h : ∫ x, |x| ∂W = 0) : ∫ x, x⁻ ∂W = 0 :=
      le_antisymm (h ▸ integral_negPart_le_integral_abs hint.abs)
        (integral_nonneg fun x => negPart_nonneg x)
    rw [negativeMassFraction_def, ← sub_mul_eq_one_sub_mul_div_mul_of_imp 2 h0]
    linarith [integral_abs_eq_two_mul_integral_negPart_add_integral hint]
  · -- Without a first moment, the mean and the mean magnitude both vanish.
    -- `|x| = ‖x‖` on `ℝ`, and `x ↦ ‖x‖` is integrable exactly when `x ↦ x` is.
    have habs : ¬Integrable (fun x : ℝ => |x|) W := fun h => hint
      ((integrable_norm_iff aestronglyMeasurable_id).1 (by simpa only [id, Real.norm_eq_abs]))
    rw [integral_undef hint, integral_undef habs, mul_zero]

/-- **The effective-sample-size fraction in terms of the negative mass fraction**: it is
`(1 - 2ε)²` times the effective-sample-size fraction of the law of the magnitudes `|x|`. -/
theorem effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_mul_map_abs
    (W : Measure ℝ) :
    effectiveSampleSizeFraction W = (1 - 2 * negativeMassFraction W) ^ 2 *
      effectiveSampleSizeFraction (W.map fun x => |x|) := by
  rw [effectiveSampleSizeFraction_map_abs, effectiveSampleSizeFraction_def,
    integral_eq_one_sub_two_mul_negativeMassFraction_mul_integral_abs, mul_pow, mul_div_assoc]

/-- **The price of negative weights for a weight law.** A probability law of weights with
negative mass fraction `ε` has effective-sample-size fraction at most `(1 - 2ε)²`, with equality
for weights of a common non-zero magnitude
(`effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_of_abs_eq`). -/
theorem effectiveSampleSizeFraction_le_one_sub_two_mul_negativeMassFraction_sq (W : Measure ℝ)
    [IsProbabilityMeasure W] :
    effectiveSampleSizeFraction W ≤ (1 - 2 * negativeMassFraction W) ^ 2 := by
  rw [effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_mul_map_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (effectiveSampleSizeFraction_le_one _)

/-- **The price of negative weights is exact for a law of weights of a common magnitude.** For a
probability law of weights of a common non-zero magnitude `c` — unit weights `±1` when `c = 1` —
with probability `ε` of a negative weight (`negativeMassFraction_of_abs_eq`), the
effective-sample-size fraction is exactly `(1 - 2ε)²`. -/
theorem effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_of_abs_eq
    {W : Measure ℝ} [IsProbabilityMeasure W] {c : ℝ} (hc : c ≠ 0) (hW : ∀ᵐ x ∂W, |x| = c) :
    effectiveSampleSizeFraction W = (1 - 2 * negativeMassFraction W) ^ 2 := by
  rw [effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_mul_map_abs,
    effectiveSampleSizeFraction_map_abs, integral_congr_ae hW,
    integral_congr_ae (hW.mono fun x (hx : |x| = c) => by rw [← sq_abs, hx] :
      ∀ᵐ x ∂W, x ^ 2 = c ^ 2)]
  simp [hc]

/-- **The price of negative weights in terms of the probability of a negative weight.** For a
probability law of weights of a common non-zero magnitude `c` — unit weights `±1` when `c = 1` —
the effective-sample-size fraction is exactly `(1 - 2 P(w < 0))²`. -/
theorem effectiveSampleSizeFraction_eq_one_sub_two_mul_measureReal_Iio_sq_of_abs_eq
    {W : Measure ℝ} [IsProbabilityMeasure W] {c : ℝ} (hc : c ≠ 0) (hW : ∀ᵐ x ∂W, |x| = c) :
    effectiveSampleSizeFraction W = (1 - 2 * W.real (Set.Iio 0)) ^ 2 := by
  rw [effectiveSampleSizeFraction_eq_one_sub_two_mul_negativeMassFraction_sq_of_abs_eq hc hW,
    negativeMassFraction_of_abs_eq hW]

end EpsilonEridani.WeightedSample
