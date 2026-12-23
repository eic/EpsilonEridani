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
import EpsilonEridani.Mathematics.MeasureTheory.Function.L1Space.IntegrableExtensions

/-!
# Dipole curvature at a transverse momentum cutoff

The transverse momentum cutoff regularizes the second moment even when the uncut moment
has a Coulomb logarithmic divergence. We apply the same cutoff to the scattering density in
the subtracted Fourier representation of the dipole cross section. The Laplacian of the
regularized dipole cross section at zero separation is exactly `4π²` times the cutoff second
moment. Multiplication by the local density and division by `4π²` thus gives the transverse
momentum diffusion coefficient per unit length. The factor `4π²` is required by the Fourier
atom convention used in `Scattering`.

The Laplacian identity uses PhyslibAlpha's `FourierIntegral.laplacian_fourierInvIntegral`
at zero separation. It holds for any integrable density with finite second moment.
The bounded momentum domain ensures all the requisite weighted integrals exist. The quadratic
approximation has a fourth-moment remainder bound, and the difference between the regularized
and uncut dipole cross sections is bounded uniformly in the separation by twice the omitted
scattering mass. The dipole representation follows B. G. Zakharov, *Fully quantum treatment of the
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
  simp_rw [cutoffDipoleCrossSection_def, ← integral_indicator measurableSet_closedBall,
    indicator_mul_left]
  simpa only [hcast] using integral_mul_one_sub_fourierAtom_re_eq_sub_fourier
    (hσ.integrable_indicator measurableSet_closedBall) r

/-- A scattering density integrable on the cutoff ball gives a smooth dipole cross section
in the separation variable, since all momentum moments on that ball are finite. -/
theorem contDiff_cutoffDipoleCrossSection (hσ : IntegrableOn σ (closedBall 0 Λ)) :
    ContDiff ℝ ∞ (cutoffDipoleCrossSection σ Λ) := by
  simp_rw [funext (cutoffDipoleCrossSection_eq_sub_fourier hσ)]
  exact contDiff_const.sub (Complex.reCLM.contDiff.comp
    (Real.contDiff_fourier fun k _ => integrable_norm_pow_mul_norm_indicator
      (isCompact_closedBall _ _) hσ.ofReal k))

/-- The curvature in the dipole variable at zero separation is the transverse second moment
at the same momentum cutoff, multiplied by the Fourier normalization `4π²`. This yields the
moment definition of `qhat` after multiplying by the local medium density and dividing by `4π²`.
No differentiability or finite second moment of the uncut cross section is required. -/
theorem laplacian_cutoffDipoleCrossSection_zero
    (hσ : IntegrableOn σ (closedBall 0 Λ)) :
    Δ (cutoffDipoleCrossSection σ Λ) 0 =
      4 * Real.pi ^ 2 * ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q := by
  have hint := hσ.integrable_indicator measurableSet_closedBall
  have hm (k : ℕ) (_ : k ≤ 2) :
      Integrable (fun q => ‖q‖ ^ k * (closedBall 0 Λ).indicator σ q) := by
    apply (integrable_norm_iff ((by fun_prop : Continuous (fun q : EuclideanSpace ℝ (Fin 2) =>
      ‖q‖ ^ k)).aestronglyMeasurable.mul hint.aestronglyMeasurable)).mp
    change Integrable (fun q => ‖‖q‖ ^ k * (closedBall 0 Λ).indicator σ q‖)
    simpa only [norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      integrable_norm_pow_mul_norm_indicator (isCompact_closedBall _ _) hσ k
  have hrep : cutoffDipoleCrossSection σ Λ =
      fun r => ∫ q, (closedBall 0 Λ).indicator σ q * (1 - (fourierAtom r q).re) := by
    funext r
    rw [cutoffDipoleCrossSection_def, ← integral_indicator measurableSet_closedBall]
    congr 1 with q
    exact indicator_mul_left _ _ _
  rw [hrep, laplacian_integral_mul_one_sub_fourierAtom_re_zero hm,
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
  let θ (q : EuclideanSpace ℝ (Fin 2)) := 2 * Real.pi * ⟪q, r⟫_ℝ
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
  change |1 - Real.cos (θ q) - θ q ^ 2 / 2| ≤ θ q ^ 4 / 24
  rw [abs_le]
  constructor
  · linarith [Real.cos_le_one_sub_sq_div_two_add_pow_four (θ q)]
  · linarith [Real.one_sub_sq_div_two_le_cos (x := θ q), sq_nonneg (θ q ^ 2)]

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
  let σ := singleScatteringCrossSection C σDip
  have hσ : Integrable σ := integrable_singleScatteringCrossSection hc heven hlim hi hn
  have hp : ∀ q, 0 ≤ σ q := (singleScatteringCrossSection_nonneg_iff hc heven hlim hi).mpr hn
  have hf := integrable_mul_one_sub_fourierAtom_re hσ r
  rw [dipoleCrossSection_eq_integral_mul_singleScatteringCrossSection hc heven hlim hi hn hzero,
    cutoffDipoleCrossSection_def]
  change |(∫ q, σ q * (1 - (fourierAtom r q).re)) -
    (∫ q in closedBall 0 Λ, σ q * (1 - (fourierAtom r q).re))| ≤
    2 * ∫ q in (closedBall 0 Λ)ᶜ, σ q
  rw [← integral_add_compl (s := closedBall 0 Λ) measurableSet_closedBall hf]
  simp only [add_sub_cancel_left, ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hσ.integrableOn.const_mul 2)
  filter_upwards [] with q
  have h := one_sub_fourierAtom_re_mem_Icc r q
  rw [norm_mul, Real.norm_of_nonneg (hp q), Real.norm_of_nonneg h.1, mul_comm 2]
  exact mul_le_mul_of_nonneg_left h.2 (hp q)

end EpsilonEridani.Nuclear.Medium
