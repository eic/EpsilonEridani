/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Extensions of the Radon-Nikodym theorem

* `MeasureTheory.Measure.realDensityOn`: the `toReal` of the Radon–Nikodym derivative of
  `ν.restrict s` with respect to `μ`, extended by zero outside `s`. Infinite derivative values
  become zero. For `ν`-null-measurable `s`,
  it recovers the restriction when that restriction is absolutely continuous with respect to `μ`,
  has a Lebesgue decomposition, and has a finite derivative `μ`-almost everywhere
  (`MeasureTheory.Measure.withDensity_ofReal_realDensityOn`). For measurable `s` and σ-finite
  `μ`, a non-negative, almost everywhere measurable density of `ν.restrict s` with respect to
  `μ.restrict s` agrees with it `μ`-almost everywhere after extension by zero
  (`MeasureTheory.Measure.realDensityOn_ae_eq_indicator`).
* `MeasureTheory.Measure.ofReal_realDensityOn_eq_indicator`: the embedded density is the
  indicator of the embedded real-valued derivative of the restriction.
* `MeasureTheory.Measure.ofReal_realDensityOn_ae_eq_rnDeriv_restrict`: embedding the real
  density in `ℝ≥0∞` recovers the derivative of the restriction almost everywhere if it is
  almost everywhere finite and the set is null-measurable.
* `MeasureTheory.Measure.withDensity_ofReal_realDensityOn_le`: the embedded density defines
  a measure bounded by the restriction.
* `MeasureTheory.Measure.integrable_realDensityOn`: the real density is integrable on sets
  of finite `ν`-mass that are null-measurable for `μ`.
-/

public section

open Set
open scoped ENNReal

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

section

variable {ν : Measure α} {s : Set α}

/-- Embedding `realDensityOn` in `ℝ≥0∞` commutes with its extension by zero outside `s`. -/
theorem ofReal_realDensityOn_eq_indicator :
    (fun x => ENNReal.ofReal (ν.realDensityOn μ s x)) =
      s.indicator (fun x => ENNReal.ofReal ((ν.restrict s).rnDeriv μ x).toReal) := by
  rw [Measure.realDensityOn_def, ← Function.comp_def ENNReal.ofReal,
    ← Set.indicator_comp_of_zero ENNReal.ofReal_zero]
  rfl

/-- If `s` is `ν`-null-measurable and the Radon–Nikodym derivative of `ν.restrict s` with
respect to `μ` is finite `μ`-almost everywhere, embedding `realDensityOn` recovers that derivative
`μ`-almost everywhere.
This is the restricted-density form of `Measure.ofReal_toReal_rnDeriv` from
`TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv`. -/
theorem ofReal_realDensityOn_ae_eq_rnDeriv_restrict (hs : NullMeasurableSet s ν)
    (hfin : ∀ᵐ x ∂μ, (ν.restrict s).rnDeriv μ x < ⊤) :
    (fun x => ENNReal.ofReal (ν.realDensityOn μ s x)) =ᵐ[μ] (ν.restrict s).rnDeriv μ := by
  have hzero : (ν.restrict s) sᶜ = 0 := by simp [Measure.restrict_apply₀' hs]
  have houtside : (ν.restrict s).rnDeriv μ =ᵐ[μ.restrict sᶜ] 0 :=
    (ae_restrict_iff (Measure.measurable_rnDeriv _ _ (measurableSet_singleton 0))).2
      (Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero hzero)
  rw [ofReal_realDensityOn_eq_indicator]
  exact (ofReal_toReal_ae_eq hfin).indicator.trans
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero' houtside)

/-- Weighting `μ` by the embedded real density on `s` gives a measure bounded by `ν.restrict s`.
This bound holds for every set `s`. -/
theorem withDensity_ofReal_realDensityOn_le :
    μ.withDensity (fun x => ENNReal.ofReal (ν.realDensityOn μ s x)) ≤ ν.restrict s := by
  rw [ofReal_realDensityOn_eq_indicator]
  refine (withDensity_mono (g := (ν.restrict s).rnDeriv μ) (ae_of_all _ fun x => ?_)).trans
    (Measure.withDensity_rnDeriv_le _ _)
  exact Set.indicator_apply_le fun _ => ENNReal.ofReal_toReal_le

end

/-- The restriction of `ν` to a `ν`-null-measurable set `s` has density `realDensityOn ν μ s`
if the restriction is absolutely continuous with respect to `μ`, admits a Lebesgue decomposition
with respect to `μ`, and has finite Radon–Nikodym derivative `μ`-almost everywhere. -/
theorem withDensity_ofReal_realDensityOn {ν : Measure α} {s : Set α} (hs : NullMeasurableSet s ν)
    [HaveLebesgueDecomposition (ν.restrict s) μ] (hfin : ∀ᵐ x ∂μ, (ν.restrict s).rnDeriv μ x < ⊤)
    (hac : ν.restrict s ≪ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) = ν.restrict s := by
  rw [withDensity_congr_ae (ofReal_realDensityOn_ae_eq_rnDeriv_restrict hs hfin),
    withDensity_rnDeriv_eq _ _ hac]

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

/-- If `s` is null-measurable for `μ` and has finite `ν`-mass, its real density is integrable
against `μ` even when the restriction has a singular part. -/
theorem integrable_realDensityOn (ν : Measure α)
    {s : Set α} (hs : NullMeasurableSet s μ) (h : ν s ≠ ∞) :
    Integrable (ν.realDensityOn μ s) μ := by
  have hfin : ν.restrict s univ ≠ ∞ := by simpa using h
  have hint := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (ν := μ) hfin)
  rw [Measure.realDensityOn_def]
  exact hint.indicator₀ hs

end MeasureTheory.Measure
