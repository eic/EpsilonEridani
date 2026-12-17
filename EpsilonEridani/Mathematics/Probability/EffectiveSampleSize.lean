/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Probability.Moments.Variance

/-!
# The effective sample size of a weighted sample and the price of negative weights

An event generator produces a *weighted* sample: a finite family of events `i : ι`, each with a
real weight `w i` that may be negative. This file defines the two numbers that summarise how much
statistical power such a sample carries, and proves the relations between them. Throughout,
`N = Fintype.card ι` is the number of events.

* `WeightedSample.effectiveSampleSize w := (∑ w)² / ∑ w²`, Kish's effective sample size. It is
  the number of unweighted events that would give the same precision: `variance_centerMass_eq`
  computes the variance of the weighted mean `univ.centerMass w O = (∑ w O) / ∑ w` of independent
  observable values `O i`, which is at most `σ² / effectiveSampleSize w` when every `O i` has
  variance at most `σ²` (`variance_centerMass_le`) and equal to it for a common variance `σ²`
  (`variance_centerMass`), where an unweighted mean of `N` values has `σ² / N`. It never exceeds
  `N` (`effectiveSampleSize_le_card`).
* `WeightedSample.negativeFraction w := (∑_{w < 0} |w|) / ∑ |w|`, the magnitude-weighted
  fraction `ε` of negative weight. The sum of the weights is `(1 - 2ε) ∑ |w|`
  (`sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs`), so the effective sample size is
  `(1 - 2ε)²` times that of the magnitudes `|w|`
  (`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs`).

The price of negative weights follows. For any weights the effective sample size is at most
`(1 - 2ε)² N` (`effectiveSampleSize_le_one_sub_two_mul_negativeFraction_sq_mul_card`), and for
weights of a common non-zero magnitude — in particular unit weights `±1` — it is exactly
`(1 - 2ε)² N` (`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card`), with `ε`
then the plain fraction of negative events (`negativeFraction_of_abs_eq`). So a sample with a
fraction `ε` of negative weights needs at least `(1 - 2ε)⁻²` times as many events as an unweighted
one for the same precision, exactly that factor for weights of a common magnitude: for
`ε = 1/10` (`negativeFraction_one_neg_nine_pos`), the factor `25/16 = 1.5625`
(`card_div_effectiveSampleSize_one_neg_nine_pos`).

The same price holds for a law `W` of weights rather than a finite sample. Its effective-sample-size
fraction `WeightedSample.effectiveSampleSizeFraction W := (∫ x)² / ∫ x²` is the effective sample
size per event: for the empirical law of a sample it is `effectiveSampleSize w / N`
(`effectiveSampleSizeFraction_empirical`). For a probability law of unit weights it is exactly
`(1 - 2ε)²`, with `ε` the probability of a negative weight
(`effectiveSampleSizeFraction_eq_one_sub_two_mul_measureReal_Iio_sq`), and for any probability
law of square-integrable weights it is at most `(1 - 2 a⁻ / a)²`, with `a⁻ / a` the
magnitude-weighted negative fraction
(`effectiveSampleSizeFraction_le_one_sub_two_mul_setIntegral_Iio_abs_div_integral_abs_sq`).

## References

* L. Kish, *Survey Sampling*, Wiley (1965), §11.7, for the effective sample size.
* A. B. Owen, *Monte Carlo theory, methods and examples* (2013), §9.3, for the effective sample
  size of an importance sample and its interpretation through the variance of a weighted mean.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpsilonEridani.WeightedSample

variable {ι : Type*} [Fintype ι] (w : ι → ℝ)

/-! ### The effective sample size -/

/-- **Kish's effective sample size** `(∑ w)² / ∑ w²` of the weights `w i` of a weighted sample.
It is the number of unweighted events with the same statistical precision as the weighted sample
(`variance_centerMass`), and equals the number of events for an unweighted sample
(`effectiveSampleSize_const`). For a sample whose weights are all zero, or sum to zero, it is
`0`. -/
def effectiveSampleSize : ℝ := (∑ i, w i) ^ 2 / ∑ i, w i ^ 2

/-- `effectiveSampleSize w` unfolds to `(∑ w)² / ∑ w²`. -/
theorem effectiveSampleSize_def :
    effectiveSampleSize w = (∑ i, w i) ^ 2 / ∑ i, w i ^ 2 := (rfl)

/-- The effective sample size is non-negative. -/
theorem effectiveSampleSize_nonneg : 0 ≤ effectiveSampleSize w :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Rescaling every weight by the same non-zero factor leaves the effective sample size unchanged:
it depends only on the shape of the weight distribution, not on its normalisation. -/
@[simp]
theorem effectiveSampleSize_const_mul {c : ℝ} (hc : c ≠ 0) :
    effectiveSampleSize (fun i => c * w i) = effectiveSampleSize w := by
  simp only [effectiveSampleSize_def, ← mul_sum, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- An unweighted sample, all of whose weights equal the same non-zero `c`, has effective sample
size equal to its number of events. -/
theorem effectiveSampleSize_const {c : ℝ} (hc : c ≠ 0) :
    effectiveSampleSize (fun _ : ι => c) = Fintype.card ι := by
  rw [effectiveSampleSize_def, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · simp [h]
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  field_simp

/-- **The effective sample size never exceeds the number of events.** This is the Cauchy–Schwarz
inequality `(∑ w)² ≤ N ∑ w²`. -/
theorem effectiveSampleSize_le_card : effectiveSampleSize w ≤ Fintype.card ι := by
  rcases (sum_nonneg fun i _ => sq_nonneg (w i) : 0 ≤ ∑ i, w i ^ 2).eq_or_lt with h | h
  · rw [effectiveSampleSize_def, ← h, div_zero]
    exact Nat.cast_nonneg _
  · rw [effectiveSampleSize_def, div_le_iff₀ h, ← card_univ]
    exact sq_sum_le_card_mul_sum_sq

/-! ### The fraction of negative weight -/

/-- The **magnitude-weighted negative fraction** `ε = (∑_{w < 0} |w|) / ∑ |w|` of the weights
`w i`: the share of the total absolute weight carried by negative-weight events. For weights of a
common magnitude it is the fraction of negative events (`negativeFraction_of_abs_eq`). For a
sample whose weights are all zero it is `0`. -/
def negativeFraction : ℝ := (∑ i with w i < 0, |w i|) / ∑ i, |w i|

/-- `negativeFraction w` unfolds to `(∑_{w < 0} |w|) / ∑ |w|`. -/
theorem negativeFraction_def :
    negativeFraction w = (∑ i with w i < 0, |w i|) / ∑ i, |w i| := (rfl)

/-- The negative fraction is non-negative. -/
theorem negativeFraction_nonneg : 0 ≤ negativeFraction w :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The negative fraction is at most one. -/
theorem negativeFraction_le_one : negativeFraction w ≤ 1 :=
  div_le_one_of_le₀ (sum_abs_filter_neg_le_sum_abs _ w) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The negative fraction vanishes exactly when no weight is negative. -/
theorem negativeFraction_eq_zero_iff : negativeFraction w = 0 ↔ ∀ i, 0 ≤ w i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hneg
    obtain ⟨j, hj⟩ := not_forall.1 hneg
    have hj : w j < 0 := not_le.1 hj
    -- The negative weight `w j` contributes `|w j| > 0` to the numerator.
    have hpos : 0 < ∑ i with w i < 0, |w i| :=
      (abs_pos.2 hj.ne).trans_le <| single_le_sum (f := fun i => |w i|)
        (fun _ _ => abs_nonneg _) (mem_filter.2 ⟨mem_univ j, hj⟩)
    exact (div_pos hpos (hpos.trans_le (sum_abs_filter_neg_le_sum_abs _ w))).ne' h
  · have h0 : ({i | w i < 0} : Finset ι) = ∅ :=
      filter_eq_empty_iff.2 fun i _ => not_lt.2 (h i)
    simp [negativeFraction_def, h0]

/-- Rescaling every weight by the same positive factor leaves the negative fraction unchanged. -/
@[simp]
theorem negativeFraction_const_mul {c : ℝ} (hc : 0 < c) :
    negativeFraction (fun i => c * w i) = negativeFraction w := by
  have hneg (i : ι) : c * w i < 0 ↔ w i < 0 :=
    ⟨fun h => neg_of_mul_neg_right h hc.le, mul_neg_of_pos_of_neg hc⟩
  simp only [negativeFraction_def, abs_mul, abs_of_pos hc, ← mul_sum, hneg]
  exact mul_div_mul_left _ _ hc.ne'

/-- **The sum of the weights is `(1 - 2ε)` times the total absolute weight**, for `ε` the
magnitude-weighted negative fraction. A fraction `ε` of negative weight cancels a fraction `2ε` of
the total, which is the origin of the `(1 - 2ε)²` price of negative weights. -/
theorem sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs :
    ∑ i, w i = (1 - 2 * negativeFraction w) * ∑ i, |w i| := by
  rw [sum_eq_sum_abs_sub_two_mul_sum_abs_filter_neg, negativeFraction_def]
  rcases (sum_nonneg fun i _ => abs_nonneg (w i) : 0 ≤ ∑ i, |w i|).eq_or_lt with h | h
  · -- All weights vanish, and so does the absolute weight of the negative ones.
    have h0 : ∑ i with w i < 0, |w i| = 0 :=
      le_antisymm (h ▸ sum_abs_filter_neg_le_sum_abs _ w) (sum_nonneg fun _ _ => abs_nonneg _)
    rw [← h, h0]; ring
  · field_simp

/-- For weights of a common magnitude `c` — unit weights `±1` when `c = 1` — the magnitude-weighted
negative fraction is the fraction of negative-weight events. -/
theorem negativeFraction_of_abs_eq {c : ℝ} (hw : ∀ i, |w i| = c) :
    negativeFraction w = #{i | w i < 0} / Fintype.card ι := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- All weights vanish, so there are no negative-weight events.
    have h0 : ({i | w i < 0} : Finset ι) = ∅ :=
      filter_eq_empty_iff.2 fun i _ => by simp [abs_eq_zero.1 (hw i)]
    simp [negativeFraction_def, hw, h0]
  simp [negativeFraction_def, hw, mul_div_mul_right _ _ hc]

/-! ### The price of negative weights -/

/-- **The effective sample size in terms of the negative fraction**: it is `(1 - 2ε)²` times the
effective sample size of the magnitudes `|w i|`. -/
theorem effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs :
    effectiveSampleSize w =
      (1 - 2 * negativeFraction w) ^ 2 * effectiveSampleSize (fun i => |w i|) := by
  simp only [effectiveSampleSize_def, sq_abs]
  rw [sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs, mul_pow, mul_div_assoc]

/-- **The price of negative weights.** A weighted sample of `N` events with magnitude-weighted
negative fraction `ε` has effective sample size at most `(1 - 2ε)² N`: it carries the precision
of at most `(1 - 2ε)² N` unweighted events, so at least `(1 - 2ε)⁻²` times as many events are
needed (exactly that many for weights of a common non-zero magnitude,
`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card`). -/
theorem effectiveSampleSize_le_one_sub_two_mul_negativeFraction_sq_mul_card :
    effectiveSampleSize w ≤ (1 - 2 * negativeFraction w) ^ 2 * Fintype.card ι := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs]
  exact mul_le_mul_of_nonneg_left (effectiveSampleSize_le_card _) (sq_nonneg _)

/-- **The price of negative weights is exact for weights of a common magnitude.** A sample of `N`
events whose weights all have the same non-zero magnitude `c` — unit weights `±1` when `c = 1` —
and of which a fraction `ε` is negative (`negativeFraction_of_abs_eq`) has effective sample size
exactly `(1 - 2ε)² N`. -/
theorem effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ i, |w i| = c) :
    effectiveSampleSize w = (1 - 2 * negativeFraction w) ^ 2 * Fintype.card ι := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_effectiveSampleSize_abs,
    funext hw, effectiveSampleSize_const hc]

/-! ### Example: one negative weight in ten

One event of weight `-1` and nine of weight `1` have negative fraction `1/10` and effective sample
size `(1 - 2/10)² · 10 = 32/5`, so `25/16 = 1.5625` times as many such events as unweighted ones
are needed for the same precision. -/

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
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card _ one_ne_zero
    abs_one_neg_nine_pos, negativeFraction_one_neg_nine_pos]
  norm_num

/-- One weight `-1` among ten unit weights needs `25/16 = 1.5625` times as many events as an
unweighted sample for the same precision. -/
theorem card_div_effectiveSampleSize_one_neg_nine_pos :
    (Fintype.card (Fin 10) : ℝ) / effectiveSampleSize (fun i : Fin 10 => if i = 0 then -1 else 1)
      = 25 / 16 := by
  rw [effectiveSampleSize_one_neg_nine_pos]
  norm_num

/-! ### The effective sample size measures precision -/

/-- **The variance of a weighted mean.** For pairwise independent square-integrable observable
values `O i` and fixed weights `w i`, the weighted mean
`univ.centerMass w (O · ω) = (∑ w O) / ∑ w` has variance `(∑ w² Var[O]) / (∑ w)²`. This holds
with the weights held fixed, that is, conditionally on them. When the weights sum to zero the
weighted mean is `0` by the convention of `Finset.centerMass`, and both sides vanish. -/
theorem variance_centerMass_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {O : ι → Ω → ℝ}
    (hO : ∀ i, MemLp (O i) 2 P) (hindep : Pairwise fun i j => O i ⟂ᵢ[P] O j) :
    variance (fun ω => univ.centerMass w fun i => O i ω) P =
      (∑ i, w i ^ 2 * variance (O i) P) / (∑ i, w i) ^ 2 := by
  have hfun : (fun ω => univ.centerMass w fun i => O i ω) =
      fun ω => (∑ i, w i)⁻¹ * ∑ i, w i * O i ω := by
    ext ω
    simp [Finset.centerMass, smul_eq_mul]
  rw [hfun, variance_const_mul, TauCeti.Probability.variance_weighted_coordinate_sum w hO hindep]
  ring

/-- **The variance of a weighted mean is at most `σ²` over the effective sample size.** For
pairwise independent square-integrable observable values `O i`, each with variance at most `σ²`,
and fixed weights `w i`, the weighted mean `univ.centerMass w (O · ω) = (∑ w O) / ∑ w` has
variance at most `σ² / effectiveSampleSize w`; an unweighted mean of `N` such values has variance
at most `σ² / N` (`effectiveSampleSize_const`). This holds with the weights held fixed, that is,
conditionally on them; for importance weights drawn together with the events it is only the
standard approximation, which is not proved here. -/
theorem variance_centerMass_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {O : ι → Ω → ℝ}
    (hO : ∀ i, MemLp (O i) 2 P) (hindep : Pairwise fun i j => O i ⟂ᵢ[P] O j)
    {σsq : ℝ} (hvar : ∀ i, variance (O i) P ≤ σsq) :
    variance (fun ω => univ.centerMass w fun i => O i ω) P ≤ σsq / effectiveSampleSize w := by
  rw [variance_centerMass_eq w hO hindep, effectiveSampleSize_def, div_div_eq_mul_div, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (sq_nonneg _)
  rw [mul_comm σsq]
  exact mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)

/-- **The variance of a weighted mean is `σ²` over the effective sample size.** For pairwise
independent square-integrable observable values `O i`, all with variance `σ²`, and fixed weights
`w i`, the weighted mean `univ.centerMass w (O · ω) = (∑ w O) / ∑ w` has variance
`σ² / effectiveSampleSize w`. An unweighted mean of `N` such values has variance `σ² / N`
(`effectiveSampleSize_const`), so the weighted sample has the precision of
`effectiveSampleSize w` unweighted events. -/
theorem variance_centerMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {O : ι → Ω → ℝ}
    (hO : ∀ i, MemLp (O i) 2 P) (hindep : Pairwise fun i j => O i ⟂ᵢ[P] O j)
    {σsq : ℝ} (hvar : ∀ i, variance (O i) P = σsq) :
    variance (fun ω => univ.centerMass w fun i => O i ω) P = σsq / effectiveSampleSize w := by
  rw [variance_centerMass_eq w hO hindep, effectiveSampleSize_def, div_div_eq_mul_div]
  simp only [hvar, ← sum_mul]
  ring

/-! ### The effective-sample-size fraction of a weight law -/

/-- The **effective-sample-size fraction** `(∫ x)² / ∫ x²` of a law `W` of weights: the ratio by
which the precision of a sample with weights drawn from `W` falls short of that of an unweighted
sample of the same size. For the empirical law of a finite sample it is the effective sample size
divided by the number of events (`effectiveSampleSizeFraction_empirical`). -/
def effectiveSampleSizeFraction (W : Measure ℝ) : ℝ := (∫ x, x ∂W) ^ 2 / ∫ x, x ^ 2 ∂W

/-- `effectiveSampleSizeFraction W` unfolds to `(∫ x)² / ∫ x²`. -/
theorem effectiveSampleSizeFraction_def (W : Measure ℝ) :
    effectiveSampleSizeFraction W = (∫ x, x ∂W) ^ 2 / ∫ x, x ^ 2 ∂W := (rfl)

/-- The effective-sample-size fraction of the empirical law `N⁻¹ ∑ δ_{w i}` of a sample of `N`
weights is its effective sample size divided by `N`. -/
theorem effectiveSampleSizeFraction_empirical :
    effectiveSampleSizeFraction ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (w i)) =
      effectiveSampleSize w / Fintype.card ι := by
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (w i)) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (w i) := by
    rw [integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
    simp [integral_dirac, ENNReal.toReal_inv]
  rw [effectiveSampleSizeFraction_def, hint, hint, effectiveSampleSize_def]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **The price of negative weights for a law of unit weights.** If the weights drawn from a
probability law `W` all have magnitude `1`, with probability `ε` of being negative, the
effective-sample-size fraction is exactly `(1 - 2ε)²`, so `(1 - 2ε)⁻²` times as many events are
needed for the precision of an unweighted sample. -/
theorem effectiveSampleSizeFraction_eq_one_sub_two_mul_measureReal_Iio_sq {W : Measure ℝ}
    [IsProbabilityMeasure W] (hunit : ∀ᵐ x ∂W, |x| = 1) :
    effectiveSampleSizeFraction W = (1 - 2 * W.real (Set.Iio 0)) ^ 2 := by
  have h2 : ∫ x, x ^ 2 ∂W = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hunit.mono fun x hx => by simp [← sq_abs, hx])]
    simp
  -- A unit weight is `1 - 2` on the negative half-line and `1` elsewhere.
  have hw : (fun x : ℝ => x) =ᵐ[W] fun x => 1 - 2 * (Set.Iio 0).indicator 1 x :=
    hunit.mono fun x hx => by
      rcases lt_or_ge x 0 with h | h
      · rw [abs_of_neg h] at hx
        simp [Set.indicator_of_mem (show x ∈ Set.Iio 0 from h)]; linarith
      · rw [abs_of_nonneg h] at hx
        simp [hx]
  have h1 : ∫ x, x ∂W = 1 - 2 * W.real (Set.Iio 0) := by
    rw [integral_congr_ae hw, integral_sub (integrable_const _)
      (((integrable_const 1).indicator measurableSet_Iio).const_mul 2), integral_const_mul,
      integral_indicator_one measurableSet_Iio]
    simp
  rw [effectiveSampleSizeFraction_def, h1, h2, div_one]

/-- **The price of negative weights for a general weight law.** For a probability law `W` of
square-integrable weights, with `a⁻ = ∫_{x < 0} |x|` the magnitude of the negative weights and
`a = ∫ |x|` the total magnitude, the effective-sample-size fraction is at most `(1 - 2 a⁻ / a)²`.
For unit weights `a⁻ / a` is the probability of a negative weight and this is the equality
`effectiveSampleSizeFraction_eq_one_sub_two_mul_measureReal_Iio_sq`. -/
theorem effectiveSampleSizeFraction_le_one_sub_two_mul_setIntegral_Iio_abs_div_integral_abs_sq
    {W : Measure ℝ} [IsProbabilityMeasure W] (hint : Integrable (fun x => x ^ 2) W) :
    effectiveSampleSizeFraction W ≤ (1 - 2 * ((∫ x in Set.Iio 0, |x| ∂W) / ∫ x, |x| ∂W)) ^ 2 := by
  have hmem : MemLp (fun x : ℝ => x) 2 W :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint
  have hint1 : Integrable (fun x : ℝ => |x|) W := (hmem.integrable one_le_two).abs
  set a := ∫ x, |x| ∂W
  set b := ∫ x in Set.Iio 0, |x| ∂W
  -- The mean weight is the total magnitude less twice the negative magnitude.
  have hmean : ∫ x, x ∂W = a - 2 * b := by
    have : (fun x : ℝ => x) = fun x => |x| - 2 * (Set.Iio 0).indicator (fun x => |x|) x := by
      ext x
      rcases lt_or_ge x 0 with h | h
      · simp [Set.indicator_of_mem (show x ∈ Set.Iio 0 from h), abs_of_neg h]; ring
      · simp [Set.indicator_of_notMem (show x ∉ Set.Iio 0 from not_lt.2 h), abs_of_nonneg h]
    rw [this, integral_sub hint1 ((hint1.indicator measurableSet_Iio).const_mul 2),
      integral_const_mul, integral_indicator measurableSet_Iio]
  have hb : 0 ≤ b := setIntegral_nonneg measurableSet_Iio fun _ _ => abs_nonneg _
  have hba : b ≤ a :=
    setIntegral_le_integral hint1 (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hmean' : ∫ x, x ∂W = (1 - 2 * (b / a)) * a := by
    rcases (hb.trans hba).eq_or_lt with h | h
    · rw [hmean, ← h, le_antisymm (h ▸ hba) hb]; ring
    · rw [hmean]; field_simp
  -- Cauchy–Schwarz: `(∫ |x|)² ≤ ∫ x²`, the non-negativity of the variance of `|x|`.
  have hcs : a ^ 2 ≤ ∫ x, x ^ 2 ∂W := by
    have habs : MemLp (fun x : ℝ => |x|) 2 W := hmem.abs
    have := variance_nonneg (fun x : ℝ => |x|) W
    rw [variance_eq_sub habs] at this
    simpa [Pi.pow_apply, sq_abs] using this
  rw [effectiveSampleSizeFraction_def, hmean', mul_pow, mul_div_assoc]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (div_le_one_of_le₀ hcs (integral_nonneg fun _ => sq_nonneg _))

end EpsilonEridani.WeightedSample
