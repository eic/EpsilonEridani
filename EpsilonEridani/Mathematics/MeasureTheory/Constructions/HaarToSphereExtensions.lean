/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Analysis.Normed.MulAction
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
`MeasureTheory.integrableOn_lt_norm_fun_norm_addHaar`.

A radial function is in `Lᵖ` exactly when the `p`-th power of its profile is integrable with the
same weight (`MeasureTheory.memLp_fun_norm_addHaar_iff`).

The radial projection and the map reconstructing a vector from polar coordinates are
quasi-measure-preserving. Integrability against the radial measure is equivalent to weighted
integrability on the positive half-line. An integrable scalar radial profile and an integrable
angular factor extend to an integrable function on the ambient space.
-/

public section

open Set Metric Real
open scoped ENNReal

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

/-- **`Lᵖ` membership in polar coordinates.** For `0 < p < ∞`, a radial function `f ‖x‖` with a
measurable profile `f` is in `Lᵖ` if and only if `y ^ (dim E - 1) * ‖f y‖ ^ p` is integrable over
the positive half-line. -/
theorem memLp_fun_norm_addHaar_iff {F : Type*} [NormedAddCommGroup F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    MemLp (fun x ↦ f ‖x‖) p μ ↔
      IntegrableOn (fun y ↦ y ^ (Module.finrank ℝ E - 1) * ‖f y‖ ^ p.toReal) (Ioi 0) := by
  have hnorm : QuasiMeasurePreserving (fun x : E ↦ ‖x‖) μ (volume.restrict (Ioi 0)) := by
    simpa only [restrict_compl_singleton] using
      (TauCeti.quasiMeasurePreserving_norm (μ := μ)).restrict
        (s := ({0}ᶜ : Set E)) (t := Ioi 0) fun x hx ↦ norm_pos_iff.2 hx
  have hmeas : AEStronglyMeasurable (fun x : E ↦ f ‖x‖) μ := hf.comp_quasiMeasurePreserving hnorm
  rw [← integrable_norm_rpow_iff hmeas hp0 hp]
  exact integrable_fun_norm_addHaar μ (f := fun y ↦ ‖f y‖ ^ p.toReal)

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

namespace EpsilonEridani

open MeasureTheory

/-- Integrability against the radial measure `r^n dr` on positive radii is equivalent to
integrability of the weighted function over the positive half-line with Lebesgue measure. -/
theorem integrable_volumeIoiPow_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {f : ℝ → F} :
    Integrable (fun r : Ioi (0 : ℝ) ↦ f r) (Measure.volumeIoiPow n) ↔
      IntegrableOn (fun r ↦ r ^ n • f r) (Ioi 0) := by
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi, Measure.volumeIoiPow,
    integrable_withDensity_iff_integrable_smul' (measurable_subtypeVal.pow_const n).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun r ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (pow_nonneg r.property.le n)])

/-- A scalar profile integrable against the radial measure scales the extension of a function
integrable against the sphere measure to give a function integrable against Haar measure. -/
theorem integrable_smul_sphereExtend {E 𝕜 F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Y : sphere (0 : E) 1 → F} (hY : Integrable Y μ.toSphere) {g : ℝ → 𝕜}
    (hg : Integrable (fun r : Ioi (0 : ℝ) ↦ g r)
      (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :
    Integrable (fun v ↦ g ‖v‖ • TauCeti.sphereExtend Y v) μ := by
  rw [TauCeti.integrable_iff_integrable_prod_toSphere]
  refine (hg.smul_prod hY).swap.congr (ae_of_all _ fun p ↦ ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    TauCeti.norm_smul_of_mem_sphere p.2.property.le p.1,
    TauCeti.sphereExtend_smul_of_pos _ p.2.property, TauCeti.sphereExtend_coe]

end EpsilonEridani
