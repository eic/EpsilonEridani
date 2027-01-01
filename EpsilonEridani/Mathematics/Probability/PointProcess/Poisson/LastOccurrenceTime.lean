/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Probability.PointProcess.LastOccurrenceTime
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The last occurrence time of a Poisson random measure

For a Poisson random measure with σ-finite intensity `Λ` on the real line, the last occurrence
before `T` is at most `x` exactly when `(x, T]` is empty, which has probability `exp (-Λ (x, T])`.
It is before `x` exactly when `[x, T]` is empty, provided `Λ` is finite just below `x`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measurable_lastOccurrenceTime`: the last occurrence
  time is a random variable.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_lastOccurrenceTime_le`: the distribution
  function of the last occurrence time.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_lastOccurrenceTime_lt`: the probability that
  the last occurrence is strictly before a given time.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_lastOccurrenceTime_eq_bot`: the probability
  that there is no occurrence.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_lastOccurrenceTime_ne_bot_iff`: there is almost
  surely an occurrence at or before `T` exactly when `Λ (-∞, T]` is infinite.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  for Poisson processes and their void probabilities.
-/

public section

open MeasureTheory Set

open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ} {Λ : Measure ℝ}

/-- The last occurrence before `T` of a Poisson random measure is a random variable. -/
@[fun_prop]
theorem IsPoissonRandomMeasure.measurable_lastOccurrenceTime (h : IsPoissonRandomMeasure P N Λ)
    (T : ℝ) : Measurable fun ω => (N ω).lastOccurrenceTime T :=
  (Measure.measurable_lastOccurrenceTime T).comp h.measurable

/-- The last occurrence before `T` of a Poisson random measure of σ-finite intensity `Λ` is at most
`x` with probability `exp (-Λ (x, T])`, the probability that `(x, T]` is empty. -/
theorem IsPoissonRandomMeasure.measure_lastOccurrenceTime_le [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (T x : ℝ) :
    P {ω | (N ω).lastOccurrenceTime T ≤ x} = ENNReal.expNeg (Λ (Ioc x T)) := by
  rw [← h.measure_apply_eq_zero_eq_expNeg measurableSet_Ioc]
  exact measure_congr (h.ae_isIntegerValued.mono fun ω hω => hω.lastOccurrenceTime_le_iff)

/-- The last occurrence before `T` of a Poisson random measure of σ-finite intensity `Λ`, finite on
`(a, T]` for some `a < x`, is before `x` with probability `exp (-Λ [x, T])`, the probability that
`[x, T]` is empty. -/
theorem IsPoissonRandomMeasure.measure_lastOccurrenceTime_lt [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {T a x : ℝ} (hax : a < x) (ha : Λ (Ioc a T) ≠ ∞) :
    P {ω | (N ω).lastOccurrenceTime T < x} = ENNReal.expNeg (Λ (Icc x T)) := by
  rw [← h.measure_apply_eq_zero_eq_expNeg measurableSet_Icc]
  refine measure_congr ?_
  filter_upwards [h.ae_isIntegerValued, h.ae_lt_top measurableSet_Ioc ha.lt_top] with ω hω hfin
  exact hω.lastOccurrenceTime_lt_iff hax hfin.ne

/-- A Poisson random measure of σ-finite intensity `Λ` has no occurrence at or before `T` with
probability `exp (-Λ (-∞, T])`. -/
theorem IsPoissonRandomMeasure.measure_lastOccurrenceTime_eq_bot [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (T : ℝ) :
    P {ω | (N ω).lastOccurrenceTime T = ⊥} = ENNReal.expNeg (Λ (Iic T)) := by
  rw [← h.measure_apply_eq_zero_eq_expNeg measurableSet_Iic]
  exact measure_congr (h.ae_isIntegerValued.mono fun ω hω => hω.lastOccurrenceTime_eq_bot_iff)

/-- A Poisson random measure of σ-finite intensity `Λ` almost surely has an occurrence at or before
`T` exactly when `Λ (-∞, T]` is infinite. -/
theorem IsPoissonRandomMeasure.ae_lastOccurrenceTime_ne_bot_iff [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (T : ℝ) :
    (∀ᵐ ω ∂P, (N ω).lastOccurrenceTime T ≠ ⊥) ↔ Λ (Iic T) = ∞ := by
  simp only [ae_iff, not_not, h.measure_lastOccurrenceTime_eq_bot, ENNReal.coe_eq_zero,
    ENNReal.expNeg_eq_zero_iff]

end TauCeti.Probability
