/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Extensions of measures with a density

* `MeasureTheory.restrict_withDensity₀`: Mathlib's `restrict_withDensity` for null-measurable sets.
* `EpsilonEridani.withDensity_ofReal_div_eq_inv_smul`: dividing a real density by a nonzero mass
  scales its measure by the inverse mass.
* `EpsilonEridani.ae_ne_top_of_sigmaFinite_withDensity`: a σ-finite weighted measure
  has a finite density almost everywhere for the reference measure.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The restriction to a null-measurable set of a measure with a density is the restricted measure
with the same density, for any measure `μ`. Mathlib has this for measurable sets
(`restrict_withDensity`) and, when `μ` is s-finite, for all sets (`restrict_withDensity'`). -/
theorem restrict_withDensity₀ {s : Set α} (hs : NullMeasurableSet s μ) (f : α → ℝ≥0∞) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  have h := hs.toMeasurable_ae_eq
  rw [← Measure.restrict_congr_set h,
    ← Measure.restrict_congr_set (withDensity_absolutelyContinuous μ f h),
    restrict_withDensity (measurableSet_toMeasurable μ s)]

end MeasureTheory

namespace EpsilonEridani

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Dividing a real density by the real value of a nonzero mass scales its measure by the
inverse mass. For infinite mass, both measures are zero. -/
theorem withDensity_ofReal_div_eq_inv_smul {f : α → ℝ} {mass : ℝ≥0∞}
    (h₀ : mass ≠ 0) :
    (μ.withDensity fun x => ENNReal.ofReal (f x / mass.toReal)) =
      mass⁻¹ • (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  rcases eq_or_ne mass ∞ with rfl | ht
  · simp
  simp_rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h₀ ht), ENNReal.ofReal_toReal ht,
    ENNReal.div_eq_inv_mul]
  simpa only [Pi.smul_def, smul_eq_mul] using
    withDensity_smul' (μ := μ) mass⁻¹ (fun x => ENNReal.ofReal (f x)) (ENNReal.inv_ne_top.mpr h₀)

/-- If a measure weighted by an almost-everywhere measurable density is σ-finite, the
density is finite almost everywhere for the reference measure. This uses Tau Ceti's
`ae_of_forall_lintegral_ne_top_ae_restrict` to pass from finite-mass restrictions to
the whole space. -/
theorem ae_ne_top_of_sigmaFinite_withDensity {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    [SigmaFinite (μ.withDensity w)] : ∀ᵐ x ∂μ, w x ≠ ∞ :=
  ae_of_forall_lintegral_ne_top_ae_restrict (w := w) fun _ _ hs =>
    (ae_lt_top' hw.restrict hs).mono fun _ hx => hx.ne

end EpsilonEridani
