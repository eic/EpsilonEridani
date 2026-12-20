/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.PositiveDefinite.Saturation
public import TauCeti.Analysis.Bochner.BochnerTheorem
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous

/-!
# Single-scattering cross section from a saturating dipole cross section

Let `σDip r` be the dipole cross section at transverse separation `r`, in the target rest frame,
with `σDip 0 = 0` and saturation value `C` at large separation. In the finite-total-cross-section
case the dipole representation is

`σDip r = ∫ q, (1 - exp (-2πi ⟪r, q⟫)) ∂μ`,

where `μ` is the transverse single-scattering cross section. The term `1` accounts for the
zero-momentum subtraction. Thus the Fourier transform to invert is `C - σDip`, which tends to zero
at infinity. The Fourier convention is that of `TauCeti.fourierAtom`.

For continuous even saturating dipole cross sections, Bochner's theorem and conditional negative
definiteness characterize when this transform is a finite positive measure. When `C - σDip` is
integrable the measure has the density `singleScatteringCrossSection C σDip`, and its total mass
is `C`. These results supply the transverse scattering input for the diffusion moment and the
finite-intensity Lévy representation of transverse-momentum broadening.

## References

* B. G. Zakharov, *Fully quantum treatment of the Landau-Pomeranchuk-Migdal effect in QED and
  QCD*, JETP Lett. 63 (1996) 952.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, CUP 1999, chapters 1–2.
* TauCeti's `bochner`, `isPositiveDefiniteSub_iff_fourier_nonneg`, and
  `integral_fourierAtom_withDensity_re_fourierInv` give the Fourier representation and inversion.
-/

public section

open MeasureTheory Filter Bornology TauCeti
open scoped FourierTransform Topology ComplexOrder ComplexConjugate

namespace EpsilonEridani.Nuclear.Medium

variable {σDip : EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ}

/-- A continuous even dipole cross section saturating at `C` is conditionally negative definite
exactly when `C - σDip` is the Fourier transform of a unique finite positive measure on the
transverse plane. -/
theorem isCondNegDef_iff_existsUnique_scatteringMeasure
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) :
    IsCondNegDef σDip ↔ ∃! μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsFiniteMeasure μ ∧ ∀ r, ((C - σDip r : ℝ) : ℂ) = ∫ q, fourierAtom r q ∂μ := by
  rw [← bochner]
  exact (isCondNegDef_iff_isPositiveDefiniteSub_const_sub heven hlim).trans
    (and_iff_right (Complex.continuous_ofReal.comp (continuous_const.sub hc))).symm

/-- The real-valued total mass of a finite scattering measure equals `C` when the dipole cross
section vanishes at zero separation and the Fourier representation holds. -/
theorem scatteringMeasure_real_univ {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (hrep : ∀ r, ((C - σDip r : ℝ) : ℂ) = ∫ q, fourierAtom r q ∂μ)
    (hzero : σDip 0 = 0) : μ.real Set.univ = C := by
  have h := congrArg Complex.re (hrep 0)
  have hre : (∫ q, (fourierAtom 0 q).re ∂μ) = (∫ q, fourierAtom 0 q ∂μ).re :=
    integral_re (integrable_fourierAtom μ 0)
  rw [← hre] at h
  simpa only [hzero, sub_zero, Complex.ofReal_re, fourierAtom_zero_left, Complex.one_re,
    integral_const, smul_eq_mul, mul_one] using h.symm

/-- The real dipole cross section is recovered from the finite scattering measure by the
subtracted Fourier atom. Its real part is `1 - cos (2π ⟪r, q⟫)`. -/
theorem dipoleCrossSection_eq_integral_one_sub_fourierAtom_re
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (hrep : ∀ r, ((C - σDip r : ℝ) : ℂ) = ∫ q, fourierAtom r q ∂μ)
    (hzero : σDip 0 = 0) (r : EuclideanSpace ℝ (Fin 2)) :
    σDip r = ∫ q, (1 - (fourierAtom r q).re) ∂μ := by
  have h := congrArg Complex.re (hrep r)
  have hi : Integrable (fun q => (fourierAtom r q).re) μ := (integrable_fourierAtom μ r).re
  have hre : (∫ q, (fourierAtom r q).re ∂μ) = (∫ q, fourierAtom r q ∂μ).re :=
    integral_re (integrable_fourierAtom μ r)
  rw [integral_sub (integrable_const _) hi, hre, integral_const, smul_eq_mul, mul_one,
    scatteringMeasure_real_univ hrep hzero, ← h, Complex.ofReal_re, sub_sub_cancel]

/-- The differential single-scattering cross section `dσ/d²q`, the inverse Fourier transform of
the saturation deficit. For a continuous even dipole cross section the transform is real, and it
is nonnegative exactly under conditional negative definiteness when the deficit is integrable.
For a non-integrable deficit the inverse Fourier integral returns zero by convention; the
measure characterization applies without the integrability hypothesis. -/
noncomputable def singleScatteringCrossSection (C : ℝ)
    (σDip : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun q => (𝓕⁻ (fun r => ((C - σDip r : ℝ) : ℂ)) q).re

/-- The inverse Fourier formula for the differential cross section. -/
theorem singleScatteringCrossSection_def (C : ℝ) (σDip : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    singleScatteringCrossSection C σDip q = (𝓕⁻ (fun r => ((C - σDip r : ℝ) : ℂ)) q).re := (rfl)

/-- A vanishing dipole cross section and saturation value give zero scattering density. -/
@[simp]
theorem singleScatteringCrossSection_zero (q : EuclideanSpace ℝ (Fin 2)) :
    singleScatteringCrossSection 0 0 q = 0 := by
  simp [singleScatteringCrossSection_def, Real.fourierInv_eq]

/-- With integrable saturation deficit, the scattering density is continuous. -/
theorem continuous_singleScatteringCrossSection (hi : Integrable fun r => C - σDip r) :
    Continuous (singleScatteringCrossSection C σDip) := by
  unfold singleScatteringCrossSection
  exact Complex.continuous_re.comp (hi.ofReal (𝕜 := ℂ)).continuous_fourierInv

/-- For an integrable saturation deficit, the differential cross section is nonnegative exactly
when the original dipole cross section is conditionally negative definite. -/
theorem singleScatteringCrossSection_nonneg_iff
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r) :
    (∀ q, 0 ≤ singleScatteringCrossSection C σDip q) ↔ IsCondNegDef σDip := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun r => ((C - σDip r : ℝ) : ℂ)
  have hFc : Continuous F := Complex.continuous_ofReal.comp (continuous_const.sub hc)
  have hFi : Integrable F := hi.ofReal
  rw [isCondNegDef_iff_isPositiveDefiniteSub_const_sub heven hlim,
    isPositiveDefiniteSub_iff_fourier_nonneg hFi hFc]
  have hreal (q : EuclideanSpace ℝ (Fin 2)) : 𝓕 F q = ((𝓕 F q).re : ℂ) :=
    fourier_eq_re_of_map_neg_eq_conj F (fun r => by simp [F, heven r]) q
  constructor
  · intro hn q
    have h := hn (-q)
    rw [singleScatteringCrossSection_def, Real.fourierInv_eq_fourier_neg, neg_neg] at h
    rw [hreal, Complex.zero_le_real]
    exact h
  · intro hn q
    rw [singleScatteringCrossSection_def, Real.fourierInv_eq_fourier_neg]
    exact (Complex.nonneg_iff.mp (hn (-q))).1

/-- An admissible dipole cross section with integrable saturation deficit gives an integrable
scattering density, so its total cross section is finite. -/
theorem integrable_singleScatteringCrossSection
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r)
    (hn : IsCondNegDef σDip) : Integrable (singleScatteringCrossSection C σDip) := by
  have hp := (isCondNegDef_iff_isPositiveDefiniteSub_const_sub heven hlim).mp hn
  unfold singleScatteringCrossSection
  exact (integrable_fourierInv_of_posSemidef _ hp.posSemidef hi.ofReal
    (Complex.continuous_ofReal.comp (continuous_const.sub hc))).re

/-- The nonnegative scattering density of an admissible dipole cross section defines a finite
measure when the saturation deficit is integrable. -/
theorem isFiniteMeasure_withDensity_singleScatteringCrossSection
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r)
    (hn : IsCondNegDef σDip) : IsFiniteMeasure (volume.withDensity fun q =>
      ENNReal.ofReal (singleScatteringCrossSection C σDip q)) := by
  have hnonneg := (singleScatteringCrossSection_nonneg_iff hc heven hlim hi).mpr hn
  have hint := integrable_singleScatteringCrossSection hc heven hlim hi hn
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
  exact ENNReal.ofReal_ne_top

/-- The measure with the differential single-scattering density is the Fourier representing
measure of the saturation deficit. -/
theorem integral_fourierAtom_withDensity_singleScatteringCrossSection
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r)
    (hn : IsCondNegDef σDip) (r : EuclideanSpace ℝ (Fin 2)) :
    ∫ q, fourierAtom r q ∂(volume.withDensity fun q =>
      ENNReal.ofReal (singleScatteringCrossSection C σDip q)) = ((C - σDip r : ℝ) : ℂ) := by
  unfold singleScatteringCrossSection
  exact integral_fourierAtom_withDensity_re_fourierInv _
    ((isCondNegDef_iff_isPositiveDefiniteSub_const_sub heven hlim).mp hn).posSemidef
    hi.ofReal (Complex.continuous_ofReal.comp (continuous_const.sub hc)) r

/-- The total single-scattering cross section equals the saturation value when the dipole
cross section vanishes at zero separation. -/
theorem integral_singleScatteringCrossSection
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r)
    (hn : IsCondNegDef σDip) (hzero : σDip 0 = 0) :
    ∫ q, singleScatteringCrossSection C σDip q = C := by
  have hnonneg := (singleScatteringCrossSection_nonneg_iff hc heven hlim hi).mpr hn
  have hint := integrable_singleScatteringCrossSection hc heven hlim hi hn
  have : IsFiniteMeasure (volume.withDensity fun q =>
      ENNReal.ofReal (singleScatteringCrossSection C σDip q)) :=
    isFiniteMeasure_withDensity_singleScatteringCrossSection hc heven hlim hi hn
  have h := scatteringMeasure_real_univ (μ := volume.withDensity fun q =>
    ENNReal.ofReal (singleScatteringCrossSection C σDip q))
    (fun r => (integral_fourierAtom_withDensity_singleScatteringCrossSection
      hc heven hlim hi hn r).symm) hzero
  rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)] at h
  exact h

/-- The finite single-scattering density recovers the dipole cross section via the subtracted
Fourier kernel. This is the integral whose small-separation curvature gives the transverse
second moment of the scattering cross section, with the corresponding Fourier normalization. -/
theorem dipoleCrossSection_eq_integral_mul_singleScatteringCrossSection
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r)
    (hn : IsCondNegDef σDip) (hzero : σDip 0 = 0) (r : EuclideanSpace ℝ (Fin 2)) :
    σDip r = ∫ q, singleScatteringCrossSection C σDip q * (1 - (fourierAtom r q).re) := by
  have hnonneg := (singleScatteringCrossSection_nonneg_iff hc heven hlim hi).mpr hn
  let μ := volume.withDensity fun q => ENNReal.ofReal (singleScatteringCrossSection C σDip q)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_singleScatteringCrossSection
    hc heven hlim hi hn
  have h := dipoleCrossSection_eq_integral_one_sub_fourierAtom_re (μ := μ)
    (fun r => (integral_fourierAtom_withDensity_singleScatteringCrossSection
      hc heven hlim hi hn r).symm) hzero r
  unfold μ at h
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_singleScatteringCrossSection hi).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul] using h

end EpsilonEridani.Nuclear.Medium
