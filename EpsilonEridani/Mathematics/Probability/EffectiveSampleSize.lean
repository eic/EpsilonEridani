/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Probability.Moments.Variance

/-!
# The effective sample size of a weighted sample and the price of negative weights

An event generator produces a *weighted* sample: a finite family of events `i : ι`, each with a
real weight `w i` that may be negative. This file defines the two numbers that summarise how much
statistical power such a sample carries, and proves the relations between them. Throughout,
`N = Fintype.card ι` is the number of events.

* `WeightedSample.effectiveSampleSize w := (∑ w)² / ∑ w²`, Kish's effective sample size. It is
  the number of unweighted events that would give the same precision: `variance_centerMass`
  shows that for independent observable values `O i` with a common variance `σ²`, the weighted
  mean `univ.centerMass w O = (∑ w O) / ∑ w` has variance `σ² / effectiveSampleSize w`, where an
  unweighted mean of `N` values has `σ² / N`. It never exceeds `N`
  (`effectiveSampleSize_le_card`).
* `WeightedSample.negativeFraction w := (∑_{w < 0} |w|) / ∑ |w|`, the magnitude-weighted
  fraction `ε` of negative weight. The sum of the weights is `(1 - 2ε) ∑ |w|`
  (`sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs`).

The price of negative weights follows. For any weights the effective sample size is at most
`(1 - 2ε)² N` (`effectiveSampleSize_le_one_sub_two_mul_negativeFraction_sq_mul_card`), and for
weights of a common non-zero magnitude — in particular unit weights `±1` — it is exactly
`(1 - 2ε)² N` (`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card`), with `ε`
then the plain fraction of negative events (`negativeFraction_of_abs_eq`). So a sample with a
fraction `ε` of negative weights needs `(1 - 2ε)⁻²` times as many events as an unweighted one for
the same precision: for `ε = 1/10`, the factor `25/16 = 1.5625`
(`effectiveSampleSize_one_neg_nine_pos`).

## References

* L. Kish, *Survey Sampling*, Wiley (1965), §11.7, for the effective sample size.
* A. B. Owen, *Monte Carlo theory, methods and examples* (2013), §9.3, for the effective sample
  size of an importance sample and its interpretation through the variance of a weighted mean.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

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

/-- The absolute weight of the negative-weight events is at most the total absolute weight. -/
theorem sum_abs_filter_neg_le_sum_abs : ∑ i with w i < 0, |w i| ≤ ∑ i, |w i| :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- The negative fraction is non-negative. -/
theorem negativeFraction_nonneg : 0 ≤ negativeFraction w :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The negative fraction is at most one. -/
theorem negativeFraction_le_one : negativeFraction w ≤ 1 :=
  div_le_one_of_le₀ (sum_abs_filter_neg_le_sum_abs w) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The sum of the weights is the total absolute weight less twice the absolute weight of the
negative-weight events. -/
theorem sum_eq_sum_abs_sub_two_mul_sum_abs_filter_neg :
    ∑ i, w i = ∑ i, |w i| - 2 * ∑ i with w i < 0, |w i| := by
  -- On a negative weight `w = |w| - 2 |w|`; on a non-negative one `w = |w|`.
  have h : ∀ i ∈ (univ : Finset ι), w i = |w i| - 2 * if w i < 0 then |w i| else 0 := by
    intro i _
    split_ifs with hi
    · rw [abs_of_neg hi]; ring
    · rw [abs_of_nonneg (not_lt.1 hi)]; ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_filter]

/-- **The sum of the weights is `(1 - 2ε)` times the total absolute weight**, for `ε` the
magnitude-weighted negative fraction. A fraction `ε` of negative weight cancels a fraction `2ε` of
the total, which is the origin of the `(1 - 2ε)²` price of negative weights. -/
theorem sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs :
    ∑ i, w i = (1 - 2 * negativeFraction w) * ∑ i, |w i| := by
  rw [sum_eq_sum_abs_sub_two_mul_sum_abs_filter_neg, negativeFraction_def]
  rcases (sum_nonneg fun i _ => abs_nonneg (w i) : 0 ≤ ∑ i, |w i|).eq_or_lt with h | h
  · -- All weights vanish, and so does the absolute weight of the negative ones.
    have h0 : ∑ i with w i < 0, |w i| = 0 :=
      le_antisymm (h ▸ sum_abs_filter_neg_le_sum_abs w) (sum_nonneg fun _ _ => abs_nonneg _)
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
  rw [negativeFraction_def, sum_congr rfl fun i _ => hw i, sum_congr rfl fun i _ => hw i,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ hc]

/-! ### The price of negative weights -/

/-- The effective sample size in terms of the negative fraction:
`effectiveSampleSize w = (1 - 2ε)² (∑ |w|)² / ∑ w²`. -/
theorem effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul :
    effectiveSampleSize w =
      (1 - 2 * negativeFraction w) ^ 2 * (∑ i, |w i|) ^ 2 / ∑ i, w i ^ 2 := by
  rw [effectiveSampleSize_def, sum_eq_one_sub_two_mul_negativeFraction_mul_sum_abs, mul_pow]

/-- **The price of negative weights.** A weighted sample of `N` events with magnitude-weighted
negative fraction `ε` has effective sample size at most `(1 - 2ε)² N`: it carries the precision
of at most `(1 - 2ε)² N` unweighted events, so `(1 - 2ε)⁻²` times as many events are needed.
Equality holds for weights of a common non-zero magnitude
(`effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card`). -/
theorem effectiveSampleSize_le_one_sub_two_mul_negativeFraction_sq_mul_card :
    effectiveSampleSize w ≤ (1 - 2 * negativeFraction w) ^ 2 * Fintype.card ι := by
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  -- `(∑ |w|)² / ∑ w²` is the effective sample size of the magnitudes `|w|`.
  simpa only [effectiveSampleSize_def, sq_abs] using effectiveSampleSize_le_card fun i => |w i|

/-- **The price of negative weights is exact for weights of a common magnitude.** A sample of `N`
events whose weights all have the same non-zero magnitude `c` — unit weights `±1` when `c = 1` —
and of which a fraction `ε` is negative (`negativeFraction_of_abs_eq`) has effective sample size
exactly `(1 - 2ε)² N`. -/
theorem effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ i, |w i| = c) :
    effectiveSampleSize w = (1 - 2 * negativeFraction w) ^ 2 * Fintype.card ι := by
  have hsq : ∀ i ∈ (univ : Finset ι), w i ^ 2 = c ^ 2 := fun i _ => by rw [← sq_abs, hw i]
  rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul,
    sum_congr rfl fun i _ => hw i, sum_congr rfl hsq, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · simp [h]
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  field_simp

/-- **Example: one negative weight in ten.** One event of weight `-1` and nine of weight `1` have
negative fraction `1/10` and effective sample size `(1 - 2/10)² · 10 = 32/5`, so `25/16 = 1.5625`
times as many such events as unweighted ones are needed for the same precision. -/
theorem effectiveSampleSize_one_neg_nine_pos :
    negativeFraction (fun i : Fin 10 => if i = 0 then -1 else 1) = 1 / 10 ∧
      effectiveSampleSize (fun i : Fin 10 => if i = 0 then -1 else 1) = 32 / 5 ∧
      10 / effectiveSampleSize (fun i : Fin 10 => if i = 0 then -1 else 1) = 25 / 16 := by
  have hw : ∀ i : Fin 10, |(if i = 0 then -1 else 1 : ℝ)| = 1 := by
    intro i; split_ifs <;> simp
  have hε : negativeFraction (fun i : Fin 10 => if i = 0 then -1 else 1) = 1 / 10 := by
    have h0 : ({i | (if i = 0 then -1 else 1 : ℝ) < 0} : Finset (Fin 10)) = {0} := by
      ext i
      by_cases h : i = 0 <;> simp [h]
    rw [negativeFraction_of_abs_eq _ hw, h0]
    norm_num
  have hN : effectiveSampleSize (fun i : Fin 10 => if i = 0 then -1 else 1) = 32 / 5 := by
    rw [effectiveSampleSize_eq_one_sub_two_mul_negativeFraction_sq_mul_card _ one_ne_zero hw, hε]
    norm_num
  exact ⟨hε, hN, by rw [hN]; norm_num⟩

/-! ### The effective sample size measures precision -/

/-- **The variance of a weighted mean is `σ²` over the effective sample size.** For pairwise
independent square-integrable observable values `O i`, all with variance `σ²`, and fixed weights
`w i`, the weighted mean `univ.centerMass w (O · ω) = (∑ w O) / ∑ w` has variance
`σ² / effectiveSampleSize w`. An unweighted mean of `N` such values has variance `σ² / N`
(`effectiveSampleSize_const`), so the weighted sample has the precision of
`effectiveSampleSize w` unweighted events. This holds with the weights held fixed, that is,
conditionally on them; for importance weights drawn together with the events it is only the
standard approximation, which is not proved here. When the weights sum to zero the weighted mean
is `0` by the convention of `Finset.centerMass`, and both sides vanish. -/
theorem variance_centerMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {O : ι → Ω → ℝ}
    (hO : ∀ i, MemLp (O i) 2 P) (hindep : Pairwise fun i j => O i ⟂ᵢ[P] O j)
    {σsq : ℝ} (hvar : ∀ i, variance (O i) P = σsq) :
    variance (fun ω => univ.centerMass w fun i => O i ω) P = σsq / effectiveSampleSize w := by
  have hsum : variance (∑ i, fun ω => w i * O i ω) P = σsq * ∑ i, w i ^ 2 := by
    rw [IndepFun.variance_sum (fun i _ => (hO i).const_mul (w i))
      fun i _ j _ hij => (hindep hij).comp (measurable_const_mul (w i))
        (measurable_const_mul (w j)), mul_sum]
    exact sum_congr rfl fun i _ => by rw [variance_const_mul, hvar i, mul_comm]
  have hfun : (fun ω => univ.centerMass w fun i => O i ω) =
      fun ω => (∑ i, w i)⁻¹ * (∑ i, fun ω => w i * O i ω) ω := by
    ext ω
    simp [Finset.centerMass, Finset.sum_apply, smul_eq_mul]
  rw [hfun, variance_const_mul, hsum, effectiveSampleSize_def, div_div_eq_mul_div, inv_pow,
    inv_mul_eq_div]

end EpsilonEridani.WeightedSample
