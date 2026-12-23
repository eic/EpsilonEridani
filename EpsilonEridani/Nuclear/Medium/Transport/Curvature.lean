/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Transport.Scattering
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Bochner.Fourier.Convention

/-!
# Dipole curvature at a transverse momentum cutoff

The transverse momentum cutoff regularizes the second moment even when the uncut moment
has a Coulomb logarithmic divergence. We apply the same cutoff to the scattering density in
the subtracted Fourier representation of the dipole cross section. The Laplacian of the
regularized dipole cross section at zero separation is exactly `4π²` times the cutoff second
moment. Multiplication by the local density and division by `4π²` thus gives the transverse
momentum diffusion coefficient per unit length. The factor `4π²` is required by the Fourier
atom convention used in `Scattering`.

The Laplacian identity specializes the argument of TauCeti's `laplacian_fourier` at zero
separation using Mathlib's Fourier derivative formula and the trace in an orthonormal basis.
The bounded momentum domain ensures all the requisite weighted integrals exist. The quadratic
approximation has a fourth-moment remainder bound, and the difference between the regularized
and uncut dipole cross sections is bounded uniformly in the separation by the omitted scattering
mass. The dipole representation follows B. G. Zakharov, *Fully quantum treatment of the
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
  have ha : Continuous (fourierAtom r) := continuous_fourierAtom r
  have hi : IntegrableOn (fun q => fourierAtom r q * (σ q : ℂ)) (closedBall 0 Λ) :=
    hσ.ofReal.continuousOn_mul ha.continuousOn (isCompact_closedBall _ _)
  rw [cutoffDipoleCrossSection_def, fourier_eq_integral_fourierAtom_mul]
  have heq : (fun q => fourierAtom r q * ((closedBall 0 Λ).indicator
      (fun q => (σ q : ℂ)) q)) = (closedBall 0 Λ).indicator
      (fun q => fourierAtom r q * (σ q : ℂ)) := by
    ext q
    exact (Set.indicator_mul_right _ _ _).symm
  have hre : (∫ q in closedBall 0 Λ, (fourierAtom r q * (σ q : ℂ)).re) =
      (∫ q in closedBall 0 Λ, fourierAtom r q * (σ q : ℂ)).re := integral_re hi
  rw [heq, integral_indicator measurableSet_closedBall, ← hre]
  simp_rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_comm _ (σ _), mul_sub, mul_one]
  exact integral_sub hσ (IntegrableOn.mul_continuousOn hσ
    (Complex.continuous_re.comp ha).continuousOn (isCompact_closedBall _ _))

private theorem integrable_moment_cutoff (hσ : IntegrableOn σ (closedBall 0 Λ)) (k : ℕ) :
    Integrable fun q => ‖q‖ ^ k * ‖(closedBall 0 Λ).indicator (fun q => (σ q : ℂ)) q‖ := by
  have hi : IntegrableOn (fun q => ‖q‖ ^ k * ‖σ q‖) (closedBall 0 Λ) :=
    IntegrableOn.continuousOn_mul (by fun_prop) hσ.norm (isCompact_closedBall _ _)
  convert hi.integrable_indicator measurableSet_closedBall using 1
  ext q
  rw [norm_indicator_eq_indicator_norm]
  simp only [Complex.norm_real]
  exact (Set.indicator_mul_right (closedBall 0 Λ)
    (fun q : EuclideanSpace ℝ (Fin 2) => ‖q‖ ^ k) (fun q => ‖σ q‖)).symm

/-- A scattering density integrable on the cutoff ball gives a smooth dipole cross section
in the separation variable, since all momentum moments on that ball are finite. -/
theorem contDiff_cutoffDipoleCrossSection (hσ : IntegrableOn σ (closedBall 0 Λ)) :
    ContDiff ℝ ∞ (cutoffDipoleCrossSection σ Λ) := by
  simp_rw [funext (cutoffDipoleCrossSection_eq_sub_fourier hσ)]
  exact contDiff_const.sub (Complex.reCLM.contDiff.comp
    (Real.contDiff_fourier fun k _ => integrable_moment_cutoff hσ k))

/-- The curvature in the dipole variable at zero separation is the transverse second moment
at the same momentum cutoff, multiplied by the Fourier normalization `4π²`. This yields the
moment definition of `qhat` after multiplying by the local medium density and dividing by `4π²`.
No differentiability or finite second moment of the uncut cross section is required. -/
theorem laplacian_cutoffDipoleCrossSection_zero
    (hσ : IntegrableOn σ (closedBall 0 Λ)) :
    Δ (cutoffDipoleCrossSection σ Λ) 0 =
      4 * Real.pi ^ 2 * ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
    (closedBall 0 Λ).indicator fun q => (σ q : ℂ)
  have hf : Integrable f := hσ.ofReal.integrable_indicator measurableSet_closedBall
  have hc : ContDiff ℝ 2 (𝓕 f) := Real.contDiff_fourier fun k _ => integrable_moment_cutoff hσ k
  have hrep : cutoffDipoleCrossSection σ Λ =
      (fun _ => ∫ q in closedBall 0 Λ, σ q) - Complex.reCLM ∘ 𝓕 f :=
    funext (cutoffDipoleCrossSection_eq_sub_fourier hσ)
  -- At zero separation the second Fourier derivative has no oscillatory factor. Summing
  -- the diagonal second derivatives uses Parseval's identity for an orthonormal basis.
  -- The general TauCeti Laplacian symbol module imports temperate-growth declarations
  -- that collide with Physlib, so apply Mathlib's Fourier derivative formula directly.
  have hd : Δ (𝓕 f) 0 = ∫ q, ((-(4 * Real.pi ^ 2 * ‖q‖ ^ 2) : ℝ) : ℂ) * f q := by
    have hint : Integrable (fun q => VectorFourier.fourierPowSMulRight (innerSL ℝ) f q 2) :=
      VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ)
        (integrable_moment_cutoff hσ 2) hf.aestronglyMeasurable
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      Real.iteratedFDeriv_fourier (f := f) (fun k _ => integrable_moment_cutoff hσ k)
        hf.aestronglyMeasurable le_rfl]
    simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
      ContinuousMultilinearMap.integral_apply hint]
    rw [← integral_finsetSum]
    swap
    · intro i _
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => _) ℂ _).integrable_comp hint
    congr 1 with q
    have hsum : ∑ i, innerSL ℝ q ((stdOrthonormalBasis ℝ _) i) *
        innerSL ℝ q ((stdOrthonormalBasis ℝ _) i) = ‖q‖ ^ 2 := by
      simp only [innerSL_apply_apply, ← sq, (stdOrthonormalBasis ℝ _).sum_sq_inner_left]
    simp only [VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Finset.smul_sum, ← Finset.sum_smul, hsum, ← Complex.coe_smul, smul_smul, smul_eq_mul]
    congr 1
    push_cast
    linear_combination (4 * Real.pi ^ 2 * ‖q‖ ^ 2 : ℂ) * Complex.I_sq
  rw [hrep, ContDiffAt.laplacian_sub contDiffAt_const (Complex.reCLM.contDiff.comp hc).contDiffAt,
    laplacian_const, Pi.zero_apply, zero_sub, hc.contDiffAt.laplacian_CLM_comp_left,
    Function.comp_apply, Complex.reCLM_apply, hd]
  have heq : (fun q => ((-(4 * Real.pi ^ 2 * ‖q‖ ^ 2) : ℝ) : ℂ) * f q) =
      (closedBall 0 Λ).indicator (fun q => ((-(4 * Real.pi ^ 2 * (‖q‖ ^ 2 * σ q)) : ℝ) : ℂ)) := by
    ext q
    by_cases hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ
    · simp [f, hq, mul_assoc]
    · simp [f, hq]
  rw [heq, integral_indicator measurableSet_closedBall, integral_complex_ofReal, Complex.ofReal_re]
  rw [integral_neg, neg_neg, integral_const_mul]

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
  have hatom (q : EuclideanSpace ℝ (Fin 2)) : (fourierAtom r q).re = Real.cos (θ q) := by
    simp [fourierAtom_apply, Complex.exp_re, θ, Complex.mul_re, Complex.mul_im, mul_assoc]
  have hσ₁ : IntegrableOn (fun q => σ q * (1 - (fourierAtom r q).re)) (closedBall 0 Λ) :=
    hσ.mul_continuousOn (continuous_const.sub (Complex.continuous_re.comp
      (continuous_fourierAtom r))).continuousOn (isCompact_closedBall _ _)
  have hσ₂ : IntegrableOn (fun q => σ q * (θ q ^ 2 / 2)) (closedBall 0 Λ) :=
    hσ.mul_continuousOn (by fun_prop) (isCompact_closedBall _ _)
  have hσ₄ : IntegrableOn (fun q => |σ q| * (θ q ^ 4 / 24)) (closedBall 0 Λ) :=
    IntegrableOn.mul_continuousOn hσ.abs (by fun_prop) (isCompact_closedBall _ _)
  rw [cutoffDipoleCrossSection_def, ← integral_sub hσ₁ hσ₂, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hσ₄
  filter_upwards [] with q
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hatom]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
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
  have hb (q : EuclideanSpace ℝ (Fin 2)) : |(fourierAtom r q).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_fourierAtom r q)
  have hf : Integrable (fun q => σ q * (1 - (fourierAtom r q).re)) := by
    apply hσ.mul_bdd (c := 2) (continuous_const.sub (Complex.continuous_re.comp
      (continuous_fourierAtom r))).aestronglyMeasurable
    exact ae_of_all _ fun q => by
      simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(abs_le.mp (hb q)).1, (abs_le.mp (hb q)).2]
  rw [dipoleCrossSection_eq_integral_mul_singleScatteringCrossSection hc heven hlim hi hn hzero,
    cutoffDipoleCrossSection_def, ← integral_add_compl measurableSet_closedBall hf,
    add_sub_cancel_left, ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hσ.integrableOn.const_mul 2)
  filter_upwards [] with q
  rw [norm_mul, Real.norm_of_nonneg (hp q), Real.norm_eq_abs, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (hp q)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (hb q)).1, (abs_le.mp (hb q)).2]

end EpsilonEridani.Nuclear.Medium
