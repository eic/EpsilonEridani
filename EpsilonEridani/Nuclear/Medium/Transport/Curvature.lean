/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Transport.Scattering
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import EpsilonEridani.Mathematics.Analysis.Fourier.Laplacian
import EpsilonEridani.Mathematics.MeasureTheory.Function.LocallyIntegrableExtensions

/-!
# Dipole curvature at a transverse momentum cutoff

The transverse momentum cutoff regularizes the second moment even when the uncut moment
has a Coulomb logarithmic divergence. We apply the same cutoff to the scattering density in
the subtracted Fourier representation of the dipole cross section. The Laplacian of the
regularized dipole cross section at zero separation is exactly `4π²` times the cutoff second
moment. The factor `4π²` is required by the Fourier atom convention used in `Scattering`.

The Laplacian identity holds for any density integrable on the cutoff ball. The quadratic
approximation has a fourth-moment remainder bound. For a globally integrable density, the
difference between the regularized and uncut dipole cross sections is bounded uniformly in
separation by twice the integral of the absolute density outside the cutoff ball.
The dipole representation follows B. G. Zakharov, *Fully quantum treatment of the
Landau-Pomeranchuk-Migdal effect in QED and QCD*, JETP Lett. 63 (1996) 952.
-/

public section

open MeasureTheory Metric Set TauCeti InnerProductSpace Filter Bornology
open scoped FourierTransform Laplacian RealInnerProductSpace Topology ContDiff

namespace EpsilonEridani.Nuclear.Medium

variable {σ : EuclideanSpace ℝ (Fin 2) → ℝ} {Λ : ℝ}

/-- The subtracted dipole cross section with transverse momentum transfers restricted to
`‖q‖ ≤ Λ`, in the target rest frame. The cutoff is in momentum space. -/
noncomputable def cutoffDipoleCrossSection (σ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Λ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ q in closedBall 0 Λ, σ q * (1 - (fourierAtom r q).re)

/-- Integral representation of the cutoff dipole cross section. -/
theorem cutoffDipoleCrossSection_def (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (Λ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleCrossSection σ Λ r =
      ∫ q in closedBall 0 Λ, σ q * (1 - (fourierAtom r q).re) := (rfl)

/-- Zero separation gives zero dipole cross section at any cutoff. -/
@[simp]
theorem cutoffDipoleCrossSection_zero_right (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (Λ : ℝ) :
    cutoffDipoleCrossSection σ Λ 0 = 0 := by
  simp [cutoffDipoleCrossSection_def]

/-- With zero scattering density there is no dipole interaction. -/
@[simp]
theorem cutoffDipoleCrossSection_zero_left (Λ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleCrossSection 0 Λ r = 0 := by
  simp [cutoffDipoleCrossSection_def]

/-- The cutoff dipole cross section is even in the separation variable. -/
theorem cutoffDipoleCrossSection_even :
    Function.Even (cutoffDipoleCrossSection σ Λ) := by
  intro r
  simp only [cutoffDipoleCrossSection_def, fourierAtom_re, inner_neg_right, mul_neg, Real.cos_neg]

/-- A nonnegative scattering density on the cutoff ball gives a nonnegative dipole cross section. -/
theorem cutoffDipoleCrossSection_nonneg (hσ : ∀ q ∈ closedBall 0 Λ, 0 ≤ σ q)
    (r : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cutoffDipoleCrossSection σ Λ r := by
  rw [cutoffDipoleCrossSection_def]
  exact setIntegral_nonneg measurableSet_closedBall fun q hq =>
    mul_nonneg (hσ q hq) (one_sub_fourierAtom_re_mem_Icc r q).1

/-- The cutoff dipole cross section is the full integral against the density truncated to the
cutoff ball. -/
theorem cutoffDipoleCrossSection_eq_integral_indicator :
    cutoffDipoleCrossSection σ Λ =
      fun r => ∫ q, (closedBall 0 Λ).indicator σ q * (1 - (fourierAtom r q).re) := by
  funext r
  simp_rw [cutoffDipoleCrossSection_def, ← integral_indicator measurableSet_closedBall,
    indicator_mul_left]

/-- The cutoff cross section is the difference of the cutoff total cross section and the real
part of the Fourier transform of the truncated density. -/
theorem cutoffDipoleCrossSection_eq_sub_fourier
    (hσ : IntegrableOn σ (closedBall 0 Λ)) (r : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleCrossSection σ Λ r = (∫ q in closedBall 0 Λ, σ q) -
      (𝓕 ((closedBall 0 Λ).indicator fun q => (σ q : ℂ)) r).re := by
  have hcast : (fun q => Complex.ofReal ((closedBall 0 Λ).indicator σ q)) =
      (closedBall 0 Λ).indicator (fun q => (σ q : ℂ)) := by
    ext q
    by_cases hq : q ∈ closedBall 0 Λ <;> simp [hq]
  rw [cutoffDipoleCrossSection_eq_integral_indicator, ← integral_indicator measurableSet_closedBall]
  simpa only [hcast] using integral_mul_one_sub_fourierAtom_re_eq_sub_fourier
    (hσ.integrable_indicator measurableSet_closedBall) r

/-- A scattering density integrable on the cutoff ball gives a smooth dipole cross section
in the separation variable. -/
theorem contDiff_cutoffDipoleCrossSection (hσ : IntegrableOn σ (closedBall 0 Λ)) :
    ContDiff ℝ ∞ (cutoffDipoleCrossSection σ Λ) := by
  simp_rw [funext (cutoffDipoleCrossSection_eq_sub_fourier hσ)]
  exact contDiff_const.sub (Complex.reCLM.contDiff.comp
    (Real.contDiff_fourier fun k _ => integrable_norm_pow_mul_norm_indicator
      (isCompact_closedBall _ _) hσ.ofReal k))

/-- For a density integrable on the cutoff ball, the dipole Laplacian at zero separation is
`4π²` times the second moment `∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q`. -/
theorem laplacian_cutoffDipoleCrossSection_zero
    (hσ : IntegrableOn σ (closedBall 0 Λ)) :
    Δ (cutoffDipoleCrossSection σ Λ) 0 =
      4 * Real.pi ^ 2 * ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q := by
  have hint := hσ.integrable_indicator measurableSet_closedBall
  rw [cutoffDipoleCrossSection_eq_integral_indicator,
    laplacian_integral_mul_one_sub_fourierAtom_re_zero hint.aestronglyMeasurable
    (fun k _ => integrable_norm_pow_mul_norm_indicator (isCompact_closedBall _ _) hσ k),
    ← integral_indicator measurableSet_closedBall]
  simp only [indicator_mul_right]

/-- The quadratic small-dipole approximation has an absolute error bounded by the fourth
moment in the separation direction. This bound allows anisotropic scattering densities and
keeps the momentum cutoff explicit. -/
theorem abs_cutoffDipoleCrossSection_sub_quadratic_le
    (hσ : IntegrableOn σ (closedBall 0 Λ)) (r : EuclideanSpace ℝ (Fin 2)) :
    |cutoffDipoleCrossSection σ Λ r -
      (∫ q in closedBall 0 Λ, σ q * ((2 * Real.pi * ⟪q, r⟫_ℝ) ^ 2 / 2))| ≤
      ∫ q in closedBall 0 Λ, |σ q| * ((2 * Real.pi * ⟪q, r⟫_ℝ) ^ 4 / 24) := by
  set θ := fun q : EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * ⟪q, r⟫_ℝ with hθdef
  have hθ : Continuous θ := by fun_prop
  have hσ₁ : IntegrableOn (fun q => σ q * (1 - (fourierAtom r q).re)) (closedBall 0 Λ) :=
    integrable_mul_one_sub_fourierAtom_re hσ r
  have hσ₂ : IntegrableOn (fun q => σ q * (θ q ^ 2 / 2)) (closedBall 0 Λ) :=
    hσ.mul_continuousOn (by fun_prop) (isCompact_closedBall _ _)
  have hσ₄ : IntegrableOn (fun q => |σ q| * (θ q ^ 4 / 24)) (closedBall 0 Λ) :=
    IntegrableOn.mul_continuousOn hσ.abs (by fun_prop) (isCompact_closedBall _ _)
  rw [cutoffDipoleCrossSection_def, ← integral_sub hσ₁ hσ₂, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hσ₄
  filter_upwards [] with q
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, fourierAtom_re]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor
  · linarith [Real.cos_le_one_sub_sq_div_two_add_pow_four (θ q)]
  · linarith [Real.one_sub_sq_div_two_le_cos (x := θ q), sq_nonneg (θ q ^ 2)]

/-- For any integrable scattering density, the absolute error of the cutoff dipole integral
is bounded uniformly in separation by twice the integral of the absolute density outside
the cutoff ball. -/
theorem abs_integral_mul_one_sub_fourierAtom_re_sub_cutoffDipoleCrossSection_le
    (hσ : Integrable σ) (Λ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    |(∫ q, σ q * (1 - (fourierAtom r q).re)) - cutoffDipoleCrossSection σ Λ r| ≤
      2 * ∫ q in (closedBall 0 Λ)ᶜ, |σ q| := by
  have hf := integrable_mul_one_sub_fourierAtom_re hσ r
  rw [cutoffDipoleCrossSection_def,
    ← integral_add_compl (s := closedBall 0 Λ) measurableSet_closedBall hf]
  simp only [add_sub_cancel_left, ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hσ.norm.integrableOn.const_mul 2)
  filter_upwards [] with q
  have h := one_sub_fourierAtom_re_mem_Icc r q
  rw [norm_mul, Real.norm_of_nonneg h.1, mul_comm 2]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

/-- For an admissible saturating dipole cross section, the error due to truncating the
scattering density is uniformly bounded in the separation by twice the omitted total cross
section. This compares the regularized dipole directly with the original dipole, even when
its uncut second momentum moment diverges. -/
theorem abs_dipoleCrossSection_sub_cutoffDipoleCrossSection_le
    {σDip : EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ}
    (hc : Continuous σDip) (heven : Function.Even σDip)
    (hlim : Tendsto σDip (cobounded _) (𝓝 C)) (hi : Integrable fun r => C - σDip r)
    (hn : IsCondNegDef σDip) (hzero : σDip 0 = 0) (Λ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    |σDip r - cutoffDipoleCrossSection (singleScatteringCrossSection C σDip) Λ r| ≤
      2 * ∫ q in (closedBall 0 Λ)ᶜ, singleScatteringCrossSection C σDip q := by
  set σ := singleScatteringCrossSection C σDip with hσdef
  have hσ : Integrable σ := integrable_singleScatteringCrossSection hc heven hlim hi hn
  have hp : ∀ q, 0 ≤ σ q := (singleScatteringCrossSection_nonneg_iff hc heven hlim hi).mpr hn
  rw [dipoleCrossSection_eq_integral_mul_singleScatteringCrossSection hc heven hlim hi hn hzero,
    ← hσdef]
  simpa only [abs_of_nonneg (hp _)] using
    abs_integral_mul_one_sub_fourierAtom_re_sub_cutoffDipoleCrossSection_le hσ Λ r

end EpsilonEridani.Nuclear.Medium
