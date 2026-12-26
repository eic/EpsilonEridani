/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Extensions of measures with a density

* `MeasureTheory.restrict_withDensity₀`: Mathlib's `restrict_withDensity` for null-measurable sets.
* `MeasureTheory.Measure.realDensityOn`: the real-valued density with respect to `μ` of the
  absolutely continuous part of `ν` on a set `s`, extended by zero. When `μ` and the restriction of
  `ν` to `s` are σ-finite and that restriction is absolutely continuous, it recovers the restriction
  (`MeasureTheory.Measure.withDensity_ofReal_realDensityOn`), and every non-negative density of that
  restriction agrees with it almost everywhere
  (`MeasureTheory.Measure.realDensityOn_ae_eq_indicator`).
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The restriction to a null-measurable set of a measure with a density is the restricted measure
with the same density. Mathlib has this for measurable sets. -/
theorem restrict_withDensity₀ {s : Set α} (hs : NullMeasurableSet s μ) (f : α → ℝ≥0∞) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  have h := hs.toMeasurable_ae_eq
  rw [← Measure.restrict_congr_set h,
    ← Measure.restrict_congr_set (withDensity_absolutelyContinuous μ f h),
    restrict_withDensity (measurableSet_toMeasurable μ s)]

namespace Measure

/-- The real-valued density with respect to `μ` of the absolutely continuous part of `ν` on the set
`s`, extended by zero outside `s`. Where the density is infinite its value is `0`. -/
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

/-- A σ-finite measure restricted to a set `s`, absolutely continuous with respect to `μ`, has the
density `realDensityOn ν μ s`. -/
theorem withDensity_ofReal_realDensityOn {ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite μ] [SigmaFinite (ν.restrict s)] (hac : ν.restrict s ≪ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) = ν.restrict s := by
  have h : (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) =ᵐ[μ]
      s.indicator ((ν.restrict s).rnDeriv μ) := by
    filter_upwards [(ν.restrict s).rnDeriv_lt_top μ] with x hx
    by_cases hxs : x ∈ s <;> simp [realDensityOn_def, hxs, hx.ne]
  rw [withDensity_congr_ae h, withDensity_indicator hs, ← restrict_withDensity hs,
    withDensity_rnDeriv_eq _ _ hac, restrict_restrict hs, inter_self]

/-- A non-negative density of the restriction of `ν` to `s` agrees almost everywhere on `s` with
`realDensityOn ν μ s`. -/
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

end Measure

end MeasureTheory
