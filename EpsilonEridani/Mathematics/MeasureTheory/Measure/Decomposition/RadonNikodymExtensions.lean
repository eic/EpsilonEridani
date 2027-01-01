/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extensions of the Radon-Nikodym theorem

* `MeasureTheory.Measure.realDensityOn`: the real-valued density with respect to `μ` of the
  absolutely continuous part of `ν` on a set `s`, extended by zero. When the restriction of `ν` to
  `s` is σ-finite, has a Lebesgue decomposition with respect to `μ` (as it does when `μ` is
  σ-finite) and is absolutely continuous with respect to `μ`, it recovers the restriction
  (`MeasureTheory.Measure.withDensity_ofReal_realDensityOn`). If `μ` is σ-finite, every almost
  everywhere measurable non-negative density of the restriction agrees with it almost everywhere
  (`MeasureTheory.Measure.realDensityOn_ae_eq_indicator`).
* Without these hypotheses, the measure defined by the density is dominated by `ν.restrict s`
  (`EpsilonEridani.withDensity_ofReal_realDensityOn_le`). For measurable `s` of finite `ν`-mass,
  the real density is integrable (`EpsilonEridani.integrable_realDensityOn`).
-/

public section

open Set

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The real-valued density with respect to `μ` of the absolutely continuous part of `ν` on the set
`s`, extended by zero outside `s`. Where the density is infinite its value is `0`, and it is `0`
everywhere if `ν.restrict s` has no Lebesgue decomposition with respect to `μ`. There is one if both
are σ-finite, for example. -/
noncomputable def realDensityOn (ν μ : Measure α) (s : Set α) : α → ℝ :=
  s.indicator fun x => ((ν.restrict s).rnDeriv μ x).toReal

theorem realDensityOn_def (ν μ : Measure α) (s : Set α) :
    realDensityOn ν μ s = s.indicator fun x => ((ν.restrict s).rnDeriv μ x).toReal := (rfl)

@[simp]
theorem realDensityOn_of_notMem (ν μ : Measure α) {s : Set α} {x : α} (hx : x ∉ s) :
    realDensityOn ν μ s x = 0 := by
  rw [realDensityOn_def, indicator_of_notMem hx]

theorem realDensityOn_nonneg (ν μ : Measure α) (s : Set α) (x : α) : 0 ≤ realDensityOn ν μ s x := by
  rw [realDensityOn_def]
  exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x

@[fun_prop]
theorem measurable_realDensityOn (ν μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    Measurable (realDensityOn ν μ s) := by
  rw [realDensityOn_def]
  exact (measurable_rnDeriv _ _).ennreal_toReal.indicator hs

/-- The restriction of `ν` to a set `s` has the density `realDensityOn ν μ s` if it is σ-finite,
absolutely continuous with respect to `μ` and has a Lebesgue decomposition with respect to `μ`. -/
theorem withDensity_ofReal_realDensityOn {ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    [HaveLebesgueDecomposition (ν.restrict s) μ] [SigmaFinite (ν.restrict s)]
    (hac : ν.restrict s ≪ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) = ν.restrict s := by
  have h : (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) =ᵐ[μ]
      s.indicator ((ν.restrict s).rnDeriv μ) := by
    filter_upwards [(ν.restrict s).rnDeriv_lt_top μ] with x hx
    by_cases hxs : x ∈ s <;> simp [realDensityOn_def, hxs, hx.ne]
  rw [withDensity_congr_ae h, withDensity_indicator hs, ← restrict_withDensity hs,
    withDensity_rnDeriv_eq _ _ hac, restrict_restrict hs, inter_self]

/-- For σ-finite `μ`, a non-negative density of the restriction of `ν` to `s` agrees almost
everywhere on `s` with `realDensityOn ν μ s`. -/
theorem realDensityOn_ae_eq_indicator {ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite μ] {g : α → ℝ} (hg : AEMeasurable g (μ.restrict s))
    (hg0 : ∀ᵐ x ∂μ, x ∈ s → 0 ≤ g x)
    (h : ν.restrict s = (μ.restrict s).withDensity fun x => ENNReal.ofReal (g x)) :
    realDensityOn ν μ s =ᵐ[μ] s.indicator g := by
  have hd := rnDeriv_withDensity₀ μ ((aemeasurable_indicator_iff hs).2 hg.ennreal_ofReal)
  rw [withDensity_indicator hs, ← h] at hd
  filter_upwards [hd, hg0] with x hx hx0
  by_cases hxs : x ∈ s
  · rw [realDensityOn_def, indicator_of_mem hxs, hx, indicator_of_mem hxs, indicator_of_mem hxs,
      ENNReal.toReal_ofReal (hx0 hxs)]
  · rw [realDensityOn_of_notMem _ _ hxs, indicator_of_notMem hxs]

end MeasureTheory.Measure

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal

/-- The real density of the absolutely continuous part of a restricted measure defines
a measure dominated by the restriction. -/
theorem withDensity_ofReal_realDensityOn_le {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) (s : Set α) :
    (μ.withDensity fun x => ENNReal.ofReal (Measure.realDensityOn ν μ s x)) ≤ ν.restrict s := by
  refine (withDensity_mono (Filter.Eventually.of_forall fun x => ?_)).trans
    (Measure.withDensity_rnDeriv_le (ν.restrict s) μ)
  rw [Measure.realDensityOn_def]
  by_cases hx : x ∈ s
  · simpa only [indicator_of_mem hx] using ENNReal.ofReal_toReal_le
  · simp [indicator_of_notMem hx]

/-- The real density on a measurable set of finite mass is integrable against the reference
measure, even when the restricted measure has a singular part. -/
theorem integrable_realDensityOn {α : Type*} [MeasurableSpace α] {ν μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (h : ν s ≠ ∞) :
    Integrable (ν.realDensityOn μ s) μ := by
  have hfin : ν.restrict s univ ≠ ∞ := by simpa using h
  have hint := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (ν := μ) hfin)
  rw [Measure.realDensityOn_def]
  exact hint.indicator hs

end EpsilonEridani
