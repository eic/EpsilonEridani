/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial integrals and polar coordinate maps

Mathlib's `MeasureTheory.integral_fun_norm_addHaar` integrates a radial function `f ‖x‖` over a
finite-dimensional normed space `E` with an additive Haar measure `μ` in polar coordinates. This
module records its restriction to the points whose norm lies in a measurable set `s` of radii:

  `∫ x in (‖·‖) ⁻¹' s, f ‖x‖ ∂μ =`
    `dim E • μ.real (ball 0 1) • ∫ y in Ioi 0 ∩ s, y ^ (dim E - 1) • f y`

(`MeasureTheory.setIntegral_preimage_norm_fun_norm_addHaar`), together with the matching form of
the integrability criterion `MeasureTheory.integrable_fun_norm_addHaar`
(`MeasureTheory.integrableOn_preimage_norm_fun_norm_addHaar`). The tail case `s = Ioi R`, over the
separations beyond a radius `R ≥ 0`, is `MeasureTheory.setIntegral_lt_norm_fun_norm_addHaar` and
`MeasureTheory.integrableOn_lt_norm_fun_norm_addHaar`. Two such tails differ by the integral over
the shell between their radii, for any integrable function
(`MeasureTheory.setIntegral_lt_norm_sub_setIntegral_lt_norm`).

The radial projection and the map reconstructing a vector from polar coordinates are
quasi-measure-preserving.
-/

public section

open Set Metric Real

namespace MeasureTheory

/-- Projection to the radial coordinate of a polar product measure is quasi-measure-preserving
with respect to Lebesgue measure on the positive half-line. -/
theorem Measure.quasiMeasurePreserving_snd_volumeIoiPow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (n : ℕ) :
    QuasiMeasurePreserving (Prod.snd : α × Ioi (0 : ℝ) → Ioi (0 : ℝ))
      (ν.prod (Measure.volumeIoiPow n)) (volume.comap Subtype.val) :=
  Measure.quasiMeasurePreserving_snd.mono_right (by
    rw [Measure.volumeIoiPow]
    exact withDensity_absolutelyContinuous _ _)

/-- Reconstructing a vector from its unit direction and positive radius is
quasi-measure-preserving from the polar product measure to the ambient Haar measure. -/
theorem Measure.quasiMeasurePreserving_smul_toSphere_prod_volumeIoiPow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    QuasiMeasurePreserving (fun q : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ q.2.val • q.1.val)
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) μ := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hnull
  rw [Measure.map_apply (by fun_prop) hs, measure_eq_zero_iff_ae_notMem]
  exact μ.ae_toSphere_prod_volumeIoiPow_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull)

/-- For `r ≤ R`, the integral over the points with `r < ‖x‖` exceeds the integral over those with
`R < ‖x‖` by the integral over the shell `r < ‖x‖ ≤ R`. -/
theorem setIntegral_lt_norm_sub_setIntegral_lt_norm {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f : E → F} {r R : ℝ} (hrR : r ≤ R) (hf : IntegrableOn f {x | r < ‖x‖} μ) :
    (∫ x in {x | r < ‖x‖}, f x ∂μ) - ∫ x in {x | R < ‖x‖}, f x ∂μ =
      ∫ x in {x | r < ‖x‖ ∧ ‖x‖ ≤ R}, f x ∂μ := by
  rw [← setIntegral_sdiff (measurableSet_lt measurable_const measurable_norm) hf
    fun _ hx ↦ hrR.trans_lt hx]
  congr 2
  ext x
  simp

/-- Restricting a radial function to the points whose norm lies in `s` is restricting its profile
to `s`. -/
private theorem indicator_preimage_norm {E F : Type*} [Norm E] [Zero F] (s : Set ℝ) (f : ℝ → F) :
    ((‖·‖) ⁻¹' s : Set E).indicator (fun x ↦ f ‖x‖) = fun x ↦ s.indicator f ‖x‖ :=
  funext fun _ ↦ indicator_comp_right (s := s) (g := f) (‖·‖)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Polar coordinates over a set of radii.** The integral of a radial function `f ‖x‖` over the
points `x` with `‖x‖ ∈ s`, for a measurable `s`, is `dim E • μ.real (ball 0 1)` times the radial
integral `∫ y in Ioi 0 ∩ s, y ^ (dim E - 1) • f y`. -/
theorem setIntegral_preimage_norm_fun_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : ℝ → F) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in (‖·‖) ⁻¹' s, f ‖x‖ ∂μ = Module.finrank ℝ E • μ.real (ball 0 1) •
      ∫ y in Ioi 0 ∩ s, y ^ (Module.finrank ℝ E - 1) • f y := by
  rw [← integral_indicator (measurable_norm hs), indicator_preimage_norm,
    integral_fun_norm_addHaar μ, ← indicator_smul, setIntegral_indicator hs]

/-- **Integrability in polar coordinates over a set of radii.** A radial function `f ‖x‖` is
integrable over the points `x` with `‖x‖ ∈ s`, for a measurable `s`, if and only if
`y ^ (dim E - 1) • f y` is integrable over `Ioi 0 ∩ s`. -/
theorem integrableOn_preimage_norm_fun_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : ℝ → F} {s : Set ℝ} (hs : MeasurableSet s) :
    IntegrableOn (fun x ↦ f ‖x‖) ((‖·‖) ⁻¹' s) μ ↔
      IntegrableOn (fun y ↦ y ^ (Module.finrank ℝ E - 1) • f y) (Ioi 0 ∩ s) := by
  rw [← integrable_indicator_iff (measurable_norm hs), indicator_preimage_norm,
    integrable_fun_norm_addHaar μ, ← indicator_smul,
    integrableOn_indicator_iff hs.nullMeasurableSet, inter_comm]

/-- **Polar coordinates outside a ball.** The integral of a radial function `f ‖x‖` over the
points `x` with `R < ‖x‖`, for `R ≥ 0`, is `dim E • μ.real (ball 0 1)` times the radial integral
`∫ y in Ioi R, y ^ (dim E - 1) • f y`. -/
theorem setIntegral_lt_norm_fun_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] (f : ℝ → F)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in {x : E | R < ‖x‖}, f ‖x‖ ∂μ = Module.finrank ℝ E • μ.real (ball 0 1) •
      ∫ y in Ioi R, y ^ (Module.finrank ℝ E - 1) • f y := by
  have h := setIntegral_preimage_norm_fun_norm_addHaar μ f (measurableSet_Ioi (a := R))
  rwa [Ioi_inter_Ioi, max_eq_right hR] at h

/-- **Integrability in polar coordinates outside a ball.** A radial function `f ‖x‖` is
integrable over the points `x` with `R < ‖x‖`, for `R ≥ 0`, if and only if
`y ^ (dim E - 1) • f y` is integrable over `Ioi R`. -/
theorem integrableOn_lt_norm_fun_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → F}
    {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x ↦ f ‖x‖) {x : E | R < ‖x‖} μ ↔
      IntegrableOn (fun y ↦ y ^ (Module.finrank ℝ E - 1) • f y) (Ioi R) := by
  have h := integrableOn_preimage_norm_fun_norm_addHaar μ (f := f) (measurableSet_Ioi (a := R))
  rwa [Ioi_inter_Ioi, max_eq_right hR] at h

end MeasureTheory
