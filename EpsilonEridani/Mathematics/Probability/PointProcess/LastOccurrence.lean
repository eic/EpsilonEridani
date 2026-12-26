/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The last occurrence before a time

For a counting measure `μ` on the real line, `μ.lastOccurrence T` is the supremum of the occurrences
at or before `T`, as an extended real: it is `⊥` when `μ` has no occurrence there. It is the largest
occurrence when there is a largest, for example when `μ` is finite on some `(t, T]` that contains an
occurrence; occurrences that accumulate from below have a supremum that need not be one of them. It
is defined for every measure, as the supremum of the times `t` for which `(t, T]` has mass at least
one.

This is the quantity met first when the line is read *downward* from `T`, as an ordered cascade
reads its evolution scale. `MeasureTheory.Measure.occurrenceTime` of Tau Ceti is the counterpart
for a process on `[0, ∞)` read upward from its origin; a process on the whole line may have
infinitely many occurrences below `T`, and then has no first one to count from.

For a Poisson random measure with σ-finite intensity `Λ`, the last occurrence before `T` is at most
`x` exactly when `(x, T]` is empty, which has probability `exp (-Λ (x, T])`.

## Main definitions

* `MeasureTheory.Measure.lastOccurrence`: the last occurrence of a measure at or before a time.

## Main results

* `MeasureTheory.Measure.IsIntegerValued.lastOccurrence_le_iff`: for an integer-valued measure the
  last occurrence before `T` is at most `x` exactly when `(x, T]` is null.
* `MeasureTheory.Measure.IsIntegerValued.one_le_apply_singleton_of_lastOccurrence_eq`: a real last
  occurrence `s` is an occurrence, for an integer-valued measure finite on some `(t, T]` with
  `t < s`.
* `MeasureTheory.Measure.measurable_lastOccurrence`: the last occurrence depends measurably on the
  measure.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_lastOccurrence_le` and
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_lastOccurrence_eq_bot`: its distribution
  function for a Poisson random measure, and the probability that there is no occurrence.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  for Poisson processes and their void probabilities.
-/

public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {T x : ℝ}

/-- The last occurrence of `μ` at or before `T`: the supremum of the times `t` for which `(t, T]`
has mass at least one, and `⊥` if there are none. For a counting measure this is the largest atom
in `(-∞, T]`, when there is one. -/
noncomputable def lastOccurrence (μ : Measure ℝ) (T : ℝ) : EReal :=
  ⨆ (t : ℝ) (_ : 1 ≤ μ (Ioc t T)), (t : EReal)

/-- `lastOccurrence` unfolded. -/
theorem lastOccurrence_def (μ : Measure ℝ) (T : ℝ) :
    μ.lastOccurrence T = ⨆ (t : ℝ) (_ : 1 ≤ μ (Ioc t T)), (t : EReal) :=
  (rfl)

/-- The last occurrence before `T` is strictly after `b` exactly when `(t, T]` has mass at least
one for some `t` after `b`. -/
theorem lt_lastOccurrence_iff {b : EReal} :
    b < μ.lastOccurrence T ↔ ∃ t : ℝ, b < t ∧ 1 ≤ μ (Ioc t T) := by
  simp only [lastOccurrence_def, lt_iSup_iff, exists_prop, and_comm]

/-- If `(t, T]` has mass at least one, the last occurrence before `T` is not before `t`. -/
theorem le_lastOccurrence {t : ℝ} (h : 1 ≤ μ (Ioc t T)) : (t : EReal) ≤ μ.lastOccurrence T :=
  le_iSup₂_of_le t h le_rfl

/-- The last occurrence before `T` is not after `T`. -/
theorem lastOccurrence_le (μ : Measure ℝ) (T : ℝ) : μ.lastOccurrence T ≤ T := by
  refine iSup₂_le fun t ht => EReal.coe_le_coe_iff.2 (le_of_not_ge fun hTt => ?_)
  simp [Ioc_eq_empty_of_le hTt] at ht

/-- The last occurrence before `T` is never `⊤`. -/
@[simp]
theorem lastOccurrence_ne_top (μ : Measure ℝ) (T : ℝ) : μ.lastOccurrence T ≠ ⊤ :=
  ((lastOccurrence_le μ T).trans_lt (EReal.coe_lt_top T)).ne

/-- A larger measure has a later last occurrence before `T`. -/
theorem lastOccurrence_mono {ν : Measure ℝ} (h : μ ≤ ν) (T : ℝ) :
    μ.lastOccurrence T ≤ ν.lastOccurrence T :=
  iSup₂_le fun _ ht => le_lastOccurrence (ht.trans (h _))

/-- The last occurrence before `T` increases with `T`. -/
theorem monotone_lastOccurrence (μ : Measure ℝ) : Monotone μ.lastOccurrence := fun _ _ hTS =>
  iSup₂_le fun _ ht => le_lastOccurrence (ht.trans (measure_mono (Ioc_subset_Ioc_right hTS)))

/-- Only the part of the measure at or before `T` enters the last occurrence before `T`. -/
@[simp]
theorem lastOccurrence_restrict_Iic (μ : Measure ℝ) (T : ℝ) :
    (μ.restrict (Iic T)).lastOccurrence T = μ.lastOccurrence T := by
  simp only [lastOccurrence_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Iic_self]

/-- The zero measure has no occurrence. -/
@[simp]
theorem lastOccurrence_zero (T : ℝ) : (0 : Measure ℝ).lastOccurrence T = ⊥ := by
  simp [lastOccurrence_def]

/-- The last occurrence depends measurably on the measure. -/
@[fun_prop]
theorem measurable_lastOccurrence (T : ℝ) :
    Measurable fun μ : Measure ℝ => μ.lastOccurrence T := by
  refine measurable_of_Ioi fun b => ?_
  -- The witness `t` of `lt_lastOccurrence_iff` can be taken rational.
  have heq : (fun μ : Measure ℝ => μ.lastOccurrence T) ⁻¹' Ioi b =
      ⋃ (q : ℚ) (_ : b < ((q : ℝ) : EReal)), {μ | 1 ≤ μ (Ioc (q : ℝ) T)} := by
    ext μ
    simp only [mem_preimage, mem_Ioi, lt_lastOccurrence_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
    refine ⟨fun ⟨t, hbt, ht⟩ => ?_, fun ⟨q, hbq, hq⟩ => ⟨q, hbq, hq⟩⟩
    obtain ⟨q, hbq, hqt⟩ := EReal.lt_iff_exists_rat_btwn.1 hbt
    exact ⟨q, hbq, ht.trans (measure_mono (Ioc_subset_Ioc_left (EReal.coe_lt_coe_iff.1 hqt).le))⟩
  rw [heq]
  exact .iUnion fun q => .iUnion fun _ =>
    measurableSet_le measurable_const (measurable_coe measurableSet_Ioc)

/-- For an integer-valued measure, the last occurrence before `T` is at most `x` exactly when
there is no occurrence in `(x, T]`. -/
theorem IsIntegerValued.lastOccurrence_le_iff (hμ : μ.IsIntegerValued) :
    μ.lastOccurrence T ≤ x ↔ μ (Ioc x T) = 0 := by
  rw [← not_lt, lt_lastOccurrence_iff]
  refine ⟨fun h => ?_, fun h ⟨t, hxt, ht⟩ => ?_⟩
  · obtain ⟨u, -, hxu, hu⟩ := exists_seq_strictAnti_tendsto x
    refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null fun n => of_not_not fun hn =>
      h ⟨u n, EReal.coe_lt_coe_iff.2 (hxu n), hμ.one_le_apply hn⟩)
    obtain ⟨n, hn⟩ := (hu.eventually_lt_const hs.1).exists
    exact mem_iUnion.2 ⟨n, hn, hs.2⟩
  · have h0 := measure_mono_null (Ioc_subset_Ioc_left (EReal.coe_lt_coe_iff.1 hxt).le) h
    simp [h0] at ht

/-- **A real last occurrence is an occurrence.** If the last occurrence before `T` of an
integer-valued measure is the time `s`, and the measure is finite on `(t, T]` for some `t < s`, then
it has an atom at `s`. The finiteness excludes occurrences that accumulate at `s` from below. -/
theorem IsIntegerValued.one_le_apply_singleton_of_lastOccurrence_eq (hμ : μ.IsIntegerValued)
    {s t : ℝ} (hs : μ.lastOccurrence T = s) (hts : t < s) (ht : μ (Ioc t T) ≠ ∞) :
    1 ≤ μ {s} := by
  have hsT : s ≤ T := EReal.coe_le_coe_iff.1 (hs ▸ lastOccurrence_le μ T)
  obtain ⟨u, hu, hus, hlim⟩ := exists_seq_strictMono_tendsto' hts
  -- The sets `(u n, T]` have mass at least one and decrease to `[s, T]`, and `(s, T]` is null.
  have hInter : ⋂ n, Ioc (u n) T = {s} ∪ Ioc s T := by
    rw [singleton_union, insert_left_Ioc hsT]
    ext y
    simp only [mem_iInter, mem_Ioc, mem_Icc, forall_and, forall_const]
    exact and_congr_left fun _ => ⟨fun h => le_of_tendsto' hlim fun n => (h n).le,
      fun h n => (hus n).2.trans_le h⟩
  have hmeas : Tendsto (fun n => μ (Ioc (u n) T)) atTop (𝓝 (μ (⋂ n, Ioc (u n) T))) :=
    tendsto_measure_iInter_atTop (fun _ => measurableSet_Ioc.nullMeasurableSet)
      (fun _ _ hmn => Ioc_subset_Ioc_left (hu.monotone hmn))
      ⟨0, measure_ne_top_of_subset (Ioc_subset_Ioc_left (hus 0).1.le) ht⟩
  calc 1 ≤ μ (⋂ n, Ioc (u n) T) := ge_of_tendsto' hmeas fun n => by
        obtain ⟨v, hv, hv1⟩ := lt_lastOccurrence_iff.1 (hs ▸ EReal.coe_lt_coe_iff.2 (hus n).2)
        exact hv1.trans (measure_mono (Ioc_subset_Ioc_left (EReal.coe_lt_coe_iff.1 hv).le))
    _ ≤ μ {s} + μ (Ioc s T) := hInter ▸ measure_union_le _ _
    _ = μ {s} := by rw [hμ.lastOccurrence_le_iff.1 hs.le, add_zero]

/-- An integer-valued measure has no last occurrence before `T` exactly when it has no occurrence
at or before `T`. -/
theorem IsIntegerValued.lastOccurrence_eq_bot_iff (hμ : μ.IsIntegerValued) :
    μ.lastOccurrence T = ⊥ ↔ μ (Iic T) = 0 := by
  rw [EReal.eq_bot_iff_forall_lt]
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null fun n : ℕ =>
      hμ.lastOccurrence_le_iff.1 (h (-n)).le)
    obtain ⟨n, hn⟩ := exists_nat_gt (-s)
    exact mem_iUnion.2 ⟨n, neg_lt.1 hn, hs⟩
  · exact (hμ.lastOccurrence_le_iff.2 (measure_mono_null Ioc_subset_Iic_self h)).trans_lt
      (EReal.coe_lt_coe_iff.2 (sub_one_lt y))

/-- The last occurrence of a unit mass at `s` is `s` when `s` is at or before `T`, and there is
none otherwise. -/
@[simp]
theorem lastOccurrence_dirac (s T : ℝ) :
    (dirac s).lastOccurrence T = if s ≤ T then (s : EReal) else ⊥ := by
  have h := isIntegerValued_dirac s
  split_ifs with hs
  · refine le_antisymm (h.lastOccurrence_le_iff.2 (by simp)) (EReal.ge_of_forall_gt_iff_ge.1 ?_)
    exact fun t ht => le_lastOccurrence (by simp [EReal.coe_lt_coe_iff.1 ht, hs])
  · exact h.lastOccurrence_eq_bot_iff.2 (by simp [hs])

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ} {Λ : Measure ℝ}

/-- The last occurrence before `T` of a Poisson random measure of σ-finite intensity `Λ` is at most
`x` with probability `exp (-Λ (x, T])`, the probability that `(x, T]` is empty. -/
theorem IsPoissonRandomMeasure.measure_lastOccurrence_le [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (T x : ℝ) :
    P {ω | (N ω).lastOccurrence T ≤ x} = ENNReal.expNeg (Λ (Ioc x T)) := by
  rw [← h.measure_apply_eq_zero_eq_expNeg measurableSet_Ioc]
  exact measure_congr (h.ae_isIntegerValued.mono fun ω hω => hω.lastOccurrence_le_iff)

/-- A Poisson random measure of σ-finite intensity `Λ` has no occurrence at or before `T` with
probability `exp (-Λ (-∞, T])`. -/
theorem IsPoissonRandomMeasure.measure_lastOccurrence_eq_bot [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (T : ℝ) :
    P {ω | (N ω).lastOccurrence T = ⊥} = ENNReal.expNeg (Λ (Iic T)) := by
  rw [← h.measure_apply_eq_zero_eq_expNeg measurableSet_Iic]
  exact measure_congr (h.ae_isIntegerValued.mono fun ω hω => hω.lastOccurrence_eq_bot_iff)

end TauCeti.Probability
