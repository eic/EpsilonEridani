/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# The last occurrence before a time

For a counting measure `μ` on the real line, `μ.lastOccurrenceTime T` is the supremum of the
occurrences at or before `T`, as an extended real: it is `⊥` when `μ` has no occurrence there. It is
the largest occurrence when there is a largest, for example when `μ` is finite on some `(t, T]` that
contains an occurrence; occurrences that accumulate from below have a supremum that need not be one
of them. It is defined for every measure, as the supremum of the times `t` for which `(t, T]` has
mass at least one.

This is the quantity met first when the line is read *downward* from `T`, as an ordered cascade
reads its evolution scale. `MeasureTheory.Measure.occurrenceTime` of Tau Ceti is the counterpart
for a process on `[0, ∞)` read upward from its origin; a process on the whole line may have
infinitely many occurrences below `T`, and then has no first one to count from.

Its law for a Poisson random measure is in
`EpsilonEridani.Mathematics.Probability.PointProcess.Poisson.LastOccurrenceTime`.

## Main definitions

* `MeasureTheory.Measure.lastOccurrenceTime`: the last occurrence of a measure at or before a time.

## Main results

* `MeasureTheory.Measure.lastOccurrenceTime_eq_of_one_le_apply_singleton`: an occurrence at
  `s ≤ T` with none in `(s, T]` is the last occurrence before `T`.
* `MeasureTheory.Measure.IsIntegerValued.lastOccurrenceTime_le_iff`: for an integer-valued measure
  the last occurrence before `T` is at most `x` exactly when `(x, T]` is null.
* `MeasureTheory.Measure.IsIntegerValued.lastOccurrenceTime_lt_iff`: it is before `x` exactly when
  `[x, T]` is null, when the measure is finite on some `(t, T]` with `t < x`.
* `MeasureTheory.Measure.IsIntegerValued.one_le_apply_singleton_of_lastOccurrenceTime_eq`: a real
  last occurrence `s` is an occurrence, for an integer-valued measure finite on some `(t, T]` with
  `t < s`.
* `MeasureTheory.Measure.measurable_lastOccurrenceTime`: the last occurrence depends measurably on
  the measure.

## References

* TauCeti, `TauCeti.Probability.PointProcess.OccurrenceTime.Basic`: the definition of
  `lastOccurrenceTime` as an extremum over a mass threshold, its basic API and the measurability
  proof through rational times are modelled on `MeasureTheory.Measure.occurrenceTime`.
-/

public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {T x : ℝ}

/-- The last occurrence of `μ` at or before `T`: the supremum of the times `t` for which `(t, T]`
has mass at least one, and `⊥` if there are none. For a counting measure this is the largest atom
in `(-∞, T]`, when there is one (`lastOccurrenceTime_eq_of_one_le_apply_singleton`). -/
noncomputable def lastOccurrenceTime (μ : Measure ℝ) (T : ℝ) : EReal :=
  ⨆ (t : ℝ) (_ : 1 ≤ μ (Ioc t T)), (t : EReal)

/-- `lastOccurrenceTime` unfolded. -/
theorem lastOccurrenceTime_def (μ : Measure ℝ) (T : ℝ) :
    μ.lastOccurrenceTime T = ⨆ (t : ℝ) (_ : 1 ≤ μ (Ioc t T)), (t : EReal) :=
  (rfl)

/-- The last occurrence before `T` is strictly after `b` exactly when `(t, T]` has mass at least
one for some `t` after `b`. -/
theorem lt_lastOccurrenceTime_iff {b : EReal} :
    b < μ.lastOccurrenceTime T ↔ ∃ t : ℝ, b < t ∧ 1 ≤ μ (Ioc t T) := by
  simp only [lastOccurrenceTime_def, lt_iSup_iff, exists_prop, and_comm]

/-- If `(t, T]` has mass at least one, the last occurrence before `T` is not before `t`. -/
theorem le_lastOccurrenceTime {t : ℝ} (h : 1 ≤ μ (Ioc t T)) :
    (t : EReal) ≤ μ.lastOccurrenceTime T :=
  le_iSup₂_of_le t h le_rfl

/-- An occurrence at `s ≤ T`, or anywhere in `[s, T]`, puts the last occurrence before `T` at or
after `s`: this holds as soon as `[s, T]` has mass at least one. The converse is
`one_le_apply_Icc_of_le_lastOccurrenceTime`, for a measure finite just below `s`. -/
theorem le_lastOccurrenceTime_of_one_le_apply_Icc {s : ℝ} (h : 1 ≤ μ (Icc s T)) :
    (s : EReal) ≤ μ.lastOccurrenceTime T :=
  EReal.ge_of_forall_gt_iff_ge.1 fun _ ht => le_lastOccurrenceTime
    (h.trans (measure_mono (Icc_subset_Ioc (EReal.coe_lt_coe_iff.1 ht) le_rfl)))

/-- If `(x, T]` is null, the last occurrence before `T` is not after `x`. -/
theorem lastOccurrenceTime_le_of_apply_Ioc_eq_zero (h : μ (Ioc x T) = 0) :
    μ.lastOccurrenceTime T ≤ x := by
  refine iSup₂_le fun t ht => EReal.coe_le_coe_iff.2 (le_of_not_gt fun hxt => ?_)
  simp [measure_mono_null (Ioc_subset_Ioc_left hxt.le) h] at ht

/-- **The largest occurrence is the last one.** If `μ` has an atom of mass at least one at `s ≤ T`
and `(s, T]` is null, the last occurrence before `T` is `s`. -/
theorem lastOccurrenceTime_eq_of_one_le_apply_singleton {s : ℝ} (hsT : s ≤ T) (hs : 1 ≤ μ {s})
    (h : μ (Ioc s T) = 0) : μ.lastOccurrenceTime T = s :=
  (lastOccurrenceTime_le_of_apply_Ioc_eq_zero h).antisymm
    (le_lastOccurrenceTime_of_one_le_apply_Icc
      (hs.trans (measure_mono (singleton_subset_iff.2 (left_mem_Icc.2 hsT)))))

/-- The last occurrence before `T` is not after `T`. -/
theorem lastOccurrenceTime_le (μ : Measure ℝ) (T : ℝ) : μ.lastOccurrenceTime T ≤ T := by
  refine iSup₂_le fun t ht => EReal.coe_le_coe_iff.2 (le_of_not_ge fun hTt => ?_)
  simp [Ioc_eq_empty_of_le hTt] at ht

/-- The last occurrence before `T` is never `⊤`. -/
@[simp]
theorem lastOccurrenceTime_ne_top (μ : Measure ℝ) (T : ℝ) : μ.lastOccurrenceTime T ≠ ⊤ :=
  ((lastOccurrenceTime_le μ T).trans_lt (EReal.coe_lt_top T)).ne

/-- A larger measure has a later last occurrence before `T`. -/
theorem lastOccurrenceTime_mono {ν : Measure ℝ} (h : μ ≤ ν) (T : ℝ) :
    μ.lastOccurrenceTime T ≤ ν.lastOccurrenceTime T :=
  iSup₂_le fun _ ht => le_lastOccurrenceTime (ht.trans (h _))

/-- The last occurrence before `T` increases with `T`. -/
theorem monotone_lastOccurrenceTime (μ : Measure ℝ) : Monotone μ.lastOccurrenceTime :=
  fun _ _ hTS => iSup₂_le fun _ ht =>
    le_lastOccurrenceTime (ht.trans (measure_mono (Ioc_subset_Ioc_right hTS)))

/-- Only the part of the measure at or before `T` enters the last occurrence before `T`. -/
@[simp]
theorem lastOccurrenceTime_restrict_Iic (μ : Measure ℝ) (T : ℝ) :
    (μ.restrict (Iic T)).lastOccurrenceTime T = μ.lastOccurrenceTime T := by
  simp only [lastOccurrenceTime_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Iic_self]

/-- The zero measure has no occurrence. -/
@[simp]
theorem lastOccurrenceTime_zero_measure (T : ℝ) : (0 : Measure ℝ).lastOccurrenceTime T = ⊥ := by
  simp [lastOccurrenceTime_def]

/-- The last occurrence depends measurably on the measure. -/
@[fun_prop]
theorem measurable_lastOccurrenceTime (T : ℝ) :
    Measurable fun μ : Measure ℝ => μ.lastOccurrenceTime T := by
  refine measurable_of_Ioi fun b => ?_
  -- The witness `t` of `lt_lastOccurrenceTime_iff` can be taken rational.
  have heq : (fun μ : Measure ℝ => μ.lastOccurrenceTime T) ⁻¹' Ioi b =
      ⋃ (q : ℚ) (_ : b < ((q : ℝ) : EReal)), {μ | 1 ≤ μ (Ioc (q : ℝ) T)} := by
    ext μ
    simp only [mem_preimage, mem_Ioi, lt_lastOccurrenceTime_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
    refine ⟨fun ⟨t, hbt, ht⟩ => ?_, fun ⟨q, hbq, hq⟩ => ⟨q, hbq, hq⟩⟩
    obtain ⟨q, hbq, hqt⟩ := EReal.lt_iff_exists_rat_btwn.1 hbt
    exact ⟨q, hbq, ht.trans (measure_mono (Ioc_subset_Ioc_left (EReal.coe_lt_coe_iff.1 hqt).le))⟩
  rw [heq]
  exact .iUnion fun q => .iUnion fun _ =>
    measurableSet_le measurable_const (measurable_coe measurableSet_Ioc)

/-- For an integer-valued measure, the last occurrence before `T` is at most `x` exactly when
there is no occurrence in `(x, T]`. -/
@[simp]
theorem IsIntegerValued.lastOccurrenceTime_le_iff (hμ : μ.IsIntegerValued) :
    μ.lastOccurrenceTime T ≤ x ↔ μ (Ioc x T) = 0 := by
  refine ⟨fun h => ?_, lastOccurrenceTime_le_of_apply_Ioc_eq_zero⟩
  rw [← not_lt, lt_lastOccurrenceTime_iff] at h
  obtain ⟨u, -, hxu, hu⟩ := exists_seq_strictAnti_tendsto x
  refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null fun n => of_not_not fun hn =>
    h ⟨u n, EReal.coe_lt_coe_iff.2 (hxu n), hμ.one_le_apply hn⟩)
  obtain ⟨n, hn⟩ := (hu.eventually_lt_const hs.1).exists
  exact mem_iUnion.2 ⟨n, hn, hs.2⟩

/-- If the last occurrence before `T` is not before `s`, then `[s, T]` has mass at least one, for a
measure finite on `(t, T]` for some `t < s`. The finiteness excludes occurrences that accumulate at
`s` from below. -/
theorem one_le_apply_Icc_of_le_lastOccurrenceTime {s t : ℝ} (hs : s ≤ μ.lastOccurrenceTime T)
    (hts : t < s) (ht : μ (Ioc t T) ≠ ∞) : 1 ≤ μ (Icc s T) := by
  obtain ⟨u, hu, hus, hlim⟩ := exists_seq_strictMono_tendsto' hts
  -- The sets `(u n, T]` have mass at least one and decrease to `[s, T]`.
  have hInter : ⋂ n, Ioc (u n) T = Icc s T := by
    ext y
    simp only [mem_iInter, mem_Ioc, mem_Icc, forall_and, forall_const]
    exact and_congr_left fun _ => ⟨fun h => le_of_tendsto' hlim fun n => (h n).le,
      fun h n => (hus n).2.trans_le h⟩
  have hmeas : Tendsto (fun n => μ (Ioc (u n) T)) atTop (𝓝 (μ (⋂ n, Ioc (u n) T))) :=
    tendsto_measure_iInter_atTop (fun _ => measurableSet_Ioc.nullMeasurableSet)
      (fun _ _ hmn => Ioc_subset_Ioc_left (hu.monotone hmn))
      ⟨0, measure_ne_top_of_subset (Ioc_subset_Ioc_left (hus 0).1.le) ht⟩
  rw [← hInter]
  refine ge_of_tendsto' hmeas fun n => ?_
  obtain ⟨v, hv, hv1⟩ := lt_lastOccurrenceTime_iff.1
    ((EReal.coe_lt_coe_iff.2 (hus n).2).trans_le hs)
  exact hv1.trans (measure_mono (Ioc_subset_Ioc_left (EReal.coe_lt_coe_iff.1 hv).le))

/-- For an integer-valued measure finite on `(t, T]` for some `t < x`, the last occurrence before
`T` is before `x` exactly when there is no occurrence in `[x, T]`. -/
theorem IsIntegerValued.lastOccurrenceTime_lt_iff (hμ : μ.IsIntegerValued) {t : ℝ} (htx : t < x)
    (ht : μ (Ioc t T) ≠ ∞) : μ.lastOccurrenceTime T < x ↔ μ (Icc x T) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := EReal.lt_iff_exists_real_btwn.1 h
    exact measure_mono_null (Icc_subset_Ioc (EReal.coe_lt_coe_iff.1 hyx) le_rfl)
      (hμ.lastOccurrenceTime_le_iff.1 hy.le)
  · by_contra! hx
    simpa [h] using one_le_apply_Icc_of_le_lastOccurrenceTime hx htx ht

/-- **A real last occurrence is an occurrence.** If the last occurrence before `T` of an
integer-valued measure is the time `s`, and the measure is finite on `(t, T]` for some `t < s`, then
it has an atom at `s`. The finiteness excludes occurrences that accumulate at `s` from below. -/
theorem IsIntegerValued.one_le_apply_singleton_of_lastOccurrenceTime_eq (hμ : μ.IsIntegerValued)
    {s t : ℝ} (hs : μ.lastOccurrenceTime T = s) (hts : t < s) (ht : μ (Ioc t T) ≠ ∞) :
    1 ≤ μ {s} := by
  have hsT : s ≤ T := EReal.coe_le_coe_iff.1 (hs ▸ lastOccurrenceTime_le μ T)
  calc 1 ≤ μ (Icc s T) := one_le_apply_Icc_of_le_lastOccurrenceTime hs.ge hts ht
    _ = μ ({s} ∪ Ioc s T) := by rw [singleton_union, insert_left_Ioc hsT]
    _ ≤ μ {s} + μ (Ioc s T) := measure_union_le _ _
    _ = μ {s} := by rw [hμ.lastOccurrenceTime_le_iff.1 hs.le, add_zero]

/-- An integer-valued measure has no last occurrence before `T` exactly when it has no occurrence
at or before `T`. -/
@[simp]
theorem IsIntegerValued.lastOccurrenceTime_eq_bot_iff (hμ : μ.IsIntegerValued) :
    μ.lastOccurrenceTime T = ⊥ ↔ μ (Iic T) = 0 := by
  rw [EReal.eq_bot_iff_forall_lt]
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · have h0 : ∀ y : ℝ, μ (Ioc y T) = 0 := fun y => hμ.lastOccurrenceTime_le_iff.1 (h y).le
    exact tendsto_nhds_unique (tendsto_measure_Ioc_atBot μ T) (by simp [h0])
  · exact (hμ.lastOccurrenceTime_le_iff.2 (measure_mono_null Ioc_subset_Iic_self h)).trans_lt
      (EReal.coe_lt_coe_iff.2 (sub_one_lt y))

/-- The last occurrence of a unit mass at `s` is `s` when `s` is at or before `T`, and there is
none otherwise. -/
@[simp]
theorem lastOccurrenceTime_dirac (s T : ℝ) :
    (dirac s).lastOccurrenceTime T = if s ≤ T then (s : EReal) else ⊥ := by
  split_ifs with hs
  · exact lastOccurrenceTime_eq_of_one_le_apply_singleton hs (by simp) (by simp)
  · exact (isIntegerValued_dirac s).lastOccurrenceTime_eq_bot_iff.2 (by simp [hs])

end MeasureTheory.Measure
