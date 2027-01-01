/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Extensions of the Radon-Nikodym theorem

* `MeasureTheory.Measure.realDensityOn`: the real-valued density with respect to `μ` of the
  absolutely continuous part of `ν` on a set `s`, extended by zero. When the restriction of `ν` to
  `s` is σ-finite, has a Lebesgue decomposition with respect to `μ` (as it does when `μ` is
  σ-finite) and is absolutely continuous with respect to `μ`, it recovers the restriction
  (`MeasureTheory.Measure.withDensity_ofReal_realDensityOn`). If `μ` is σ-finite, every almost
  everywhere measurable non-negative density of the restriction agrees with it almost everywhere
  (`MeasureTheory.Measure.realDensityOn_ae_eq_indicator`).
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

end MeasureTheory.Measure

namespace EpsilonEridani

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν μ : Measure α} {s : Set α}

/-- When the restricted measure is σ-finite, embedding `realDensityOn` into the extended
nonnegative reals recovers the indicator of the Radon–Nikodym derivative `μ`-almost everywhere.
This uses `Measure.ofReal_toReal_rnDeriv` from
`TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv`. -/
theorem ofReal_realDensityOn_ae_eq_indicator [SigmaFinite (ν.restrict s)] :
    (fun x => ENNReal.ofReal (ν.realDensityOn μ s x)) =ᵐ[μ]
      s.indicator ((ν.restrict s).rnDeriv μ) := by
  filter_upwards [Measure.ofReal_toReal_rnDeriv (ν.restrict s) μ] with x hx
  by_cases hxs : x ∈ s <;> simp [Measure.realDensityOn_def, hxs, hx]

/-- For measurable `s` and σ-finite `ν.restrict s`, the embedded `realDensityOn` agrees
`μ`-almost everywhere with the Radon–Nikodym derivative of `ν.restrict s` with respect to `μ`. -/
theorem ofReal_realDensityOn_ae_eq_rnDeriv (hs : MeasurableSet s) [SigmaFinite (ν.restrict s)] :
    (fun x => ENNReal.ofReal (ν.realDensityOn μ s x)) =ᵐ[μ] (ν.restrict s).rnDeriv μ := by
  have hzero : (∫⁻ x in sᶜ, (ν.restrict s).rnDeriv μ x ∂μ) = 0 := by
    refine le_antisymm ((Measure.setLIntegral_rnDeriv_le sᶜ).trans_eq ?_) bot_le
    simp [Measure.restrict_apply hs.compl]
  have houtside := (ae_restrict_iff' hs.compl).1
    ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).1 hzero)
  refine ofReal_realDensityOn_ae_eq_indicator.trans ?_
  filter_upwards [houtside] with x hx
  by_cases hxs : x ∈ s
  · exact indicator_of_mem hxs _
  · simpa only [indicator_of_notMem hxs, Pi.zero_apply] using (hx hxs).symm

/-- For measurable `s` and σ-finite `ν.restrict s`, weighting `μ` by the embedded
`realDensityOn` recovers the absolutely continuous part of `ν.restrict s`. This generalizes the
conversion in `MeasureTheory.Measure.withDensity_ofReal_realDensityOn` for absolutely
continuous restrictions. -/
theorem withDensity_ofReal_realDensityOn_eq_withDensity_rnDeriv (hs : MeasurableSet s)
    [SigmaFinite (ν.restrict s)] :
    μ.withDensity (fun x => ENNReal.ofReal (ν.realDensityOn μ s x)) =
      μ.withDensity ((ν.restrict s).rnDeriv μ) :=
  withDensity_congr_ae (ofReal_realDensityOn_ae_eq_rnDeriv hs)

end EpsilonEridani

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The restriction of `ν` to a set `s` has the density `realDensityOn ν μ s` if it is σ-finite,
absolutely continuous with respect to `μ` and has a Lebesgue decomposition with respect to `μ`. -/
theorem withDensity_ofReal_realDensityOn {ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    [HaveLebesgueDecomposition (ν.restrict s) μ] [SigmaFinite (ν.restrict s)]
    (hac : ν.restrict s ≪ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) = ν.restrict s := by
  rw [EpsilonEridani.withDensity_ofReal_realDensityOn_eq_withDensity_rnDeriv hs,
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

end MeasureTheory.Measure
