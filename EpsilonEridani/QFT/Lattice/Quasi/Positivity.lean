/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Basic
public import EpsilonEridani.QFT.Lattice.Quasi.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Failure of positivity for quasi-distribution matching

A unit-integral, signed Gaussian coefficient gives a model matching convolution with a negative
quasi-distribution at zero momentum fraction. The input is a nonnegative, unit-integral density
supported on `[1/2, 1]`. The equal-time profile is an explicit Gaussian mixture whose Fourier
transform realizes the convolution at every nonzero longitudinal momentum.

The regular scaling kernel uses the `1/y` Jacobian of the matching convention in
X. Ji et al., *Large-momentum effective theory*, Rev. Mod. Phys. 93 (2021) 035005, Section III.
The coefficient here is a mathematical model. Its signed output shows why input positivity and
the number sum rule alone give no positivity theorem. The computation uses Mathlib's
`fourier_gaussian_pi` and TauCeti's `fourier_comp_smul`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Quasi

open MeasureTheory Set
open scoped FourierTransform Topology

private abbrev inputInterval : Set ℝ := Icc (1 / 2) 1

private def gaussian (t : ℝ) : ℝ := Real.exp (-Real.pi * t ^ 2)

private theorem integrable_gaussian : Integrable gaussian :=
  integrable_exp_neg_mul_sq Real.pi_pos

private theorem continuous_gaussian : Continuous gaussian := by
  unfold gaussian
  fun_prop

/-- The normalized light-cone model density, proportional to the momentum fraction on
`[1/2, 1]`. -/
def positivityModelDensity : ℝ → ℝ :=
  (Icc (1 / 2 : ℝ) 1).indicator (fun y => (8 / 3) * y)

/-- The model density in pointwise form. -/
theorem positivityModelDensity_apply (y : ℝ) :
    positivityModelDensity y = if y ∈ Icc (1 / 2 : ℝ) 1 then (8 / 3) * y else 0 := by
  classical
  exact indicator_apply _ _ _

/-- The light-cone model density is nonnegative. -/
theorem positivityModelDensity_nonneg (y : ℝ) : 0 ≤ positivityModelDensity y := by
  rw [positivityModelDensity_apply]
  split_ifs with hy
  · have := hy.1
    positivity
  · exact le_rfl

/-- The light-cone model density is Lebesgue integrable. -/
theorem integrable_positivityModelDensity : Integrable positivityModelDensity := by
  rw [positivityModelDensity, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous (fun y : ℝ => (8 / 3) * y)).integrableOn_Icc

/-- The light-cone model density has integral one. -/
theorem integral_positivityModelDensity : ∫ y, positivityModelDensity y = 1 := by
  rw [positivityModelDensity, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul]
  rw [show (fun y : ℝ => y) = (fun y : ℝ => y ^ (1 : ℕ)) by simp, integral_pow]
  norm_num

/-- The signed model matching coefficient, the difference of two Gaussians of different widths. -/
def signedGaussianCoefficient (u : ℝ) : ℝ := gaussian (u / 2) - 2 * gaussian (2 * u)

/-- The model's matching coefficient in terms of its two Gaussian contributions. -/
theorem signedGaussianCoefficient_apply (u : ℝ) :
    signedGaussianCoefficient u =
      Real.exp (-Real.pi * (u / 2) ^ 2) - 2 * Real.exp (-Real.pi * (2 * u) ^ 2) := (rfl)

/-- The signed coefficient is negative at zero momentum-fraction ratio. -/
@[simp]
theorem signedGaussianCoefficient_zero : signedGaussianCoefficient 0 = -1 := by
  norm_num [signedGaussianCoefficient_apply]

private theorem integrable_scaledGaussians :
    Integrable (fun u : ℝ => gaussian (2⁻¹ * u)) ∧
      Integrable (fun u : ℝ => 2 * gaussian (2 * u)) :=
  ⟨integrable_gaussian.comp_mul_left' (by norm_num),
    (integrable_gaussian.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2⟩

/-- The regular model coefficient is Lebesgue integrable. -/
theorem integrable_signedGaussianCoefficient : Integrable signedGaussianCoefficient := by
  unfold signedGaussianCoefficient
  simp_rw [div_eq_inv_mul]
  exact integrable_scaledGaussians.1.sub integrable_scaledGaussians.2

/-- The signed coefficient has integral one on the full momentum-fraction line. -/
theorem integral_signedGaussianCoefficient : ∫ u, signedGaussianCoefficient u = 1 := by
  simp_rw [signedGaussianCoefficient, div_eq_inv_mul]
  rw [integral_sub integrable_scaledGaussians.1 integrable_scaledGaussians.2, integral_const_mul,
    Measure.integral_comp_mul_left, Measure.integral_comp_mul_left]
  have hg : ∫ u, gaussian u = 1 := by
    simp only [gaussian]
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  norm_num [hg]

private def gaussianMixture (a t : ℝ) : ℂ :=
  ∫ y in inputInterval, (↑((8 / 3 : ℝ) * y) : ℂ) * (gaussian (a * y * t) : ℂ)

/-- Equal-time Gaussian mixture for the signed matching model. The two widths are applied to
the dimensionless separation `y P z / (2π)` at input momentum fraction `y`. -/
def signedGaussianProfile (P z : ℝ) : ℂ :=
  2 * gaussianMixture 2 (P / (2 * Real.pi) * z) -
    gaussianMixture (2⁻¹) (P / (2 * Real.pi) * z)

/-- The profile is a difference of two Gaussian mixtures over the support of the input density. -/
theorem signedGaussianProfile_def (P z : ℝ) :
    signedGaussianProfile P z =
      2 * (∫ y in Icc (1 / 2 : ℝ) 1, (↑((8 / 3 : ℝ) * y) : ℂ) *
        Complex.ofReal (Real.exp (-Real.pi * (2 * y * (P / (2 * Real.pi) * z)) ^ 2))) -
      (∫ y in Icc (1 / 2 : ℝ) 1, (↑((8 / 3 : ℝ) * y) : ℂ) *
        Complex.ofReal (Real.exp (-Real.pi * (2⁻¹ * y * (P / (2 * Real.pi) * z)) ^ 2))) := (rfl)

private theorem integrable_gaussianMixtureIntegrand {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ => (↑((8 / 3 : ℝ) * p.2) : ℂ) *
      (gaussian (a * p.2 * p.1) : ℂ)) (volume.prod (volume.restrict inputInterval)) := by
  have hdom := (integrable_gaussian.comp_mul_left' (by positivity : a / 2 ≠ 0)).mul_prod
    (integrable_const (8 / 3 : ℝ) :
      Integrable (fun _ : ℝ => (8 / 3 : ℝ)) (volume.restrict inputInterval))
  have hg := continuous_gaussian
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards with t
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy₀ : 0 ≤ y := by linarith [hy.1]
    have hweight : (8 / 3 : ℝ) * y ≤ 8 / 3 := by linarith [hy.2]
    have hsq : (a / 2 * t) ^ 2 ≤ (a * y * t) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by nlinarith [hy.1]) 2) (sq_nonneg t)
    have hgauss : gaussian (a * y * t) ≤ gaussian (a / 2 * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr Real.pi_pos.le))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3), abs_of_nonneg hy₀,
      abs_of_pos (show 0 < gaussian (a * y * t) from Real.exp_pos _)]
    calc
      _ ≤ (8 / 3 : ℝ) * gaussian (a / 2 * t) :=
        mul_le_mul hweight hgauss (Real.exp_pos _).le (by norm_num)
      _ = _ := mul_comm _ _
  · exact measurableSet_le
      (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

private theorem fourier_gaussianMixture {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕 (gaussianMixture a) x =
      ∫ y in inputInterval, (↑((8 / 3 : ℝ) / a * gaussian (x / (a * y))) : ℂ) := by
  have hF := integrable_gaussianMixtureIntegrand ha
  have hphase : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * p.1 * x) * Complex.I) *
        ((↑((8 / 3 : ℝ) * p.2) : ℂ) * (gaussian (a * p.2 * p.1) : ℂ)))
      (volume.prod (volume.restrict inputInterval)) := by
    have hg := continuous_gaussian
    refine hF.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact ae_of_all _ fun p => by simp [Complex.norm_exp]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [gaussianMixture]
  simp_rw [smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hphase]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy₀ : 0 < y := by linarith [hy.1]
  have hay : 0 < a * y := mul_pos ha hy₀
  simp_rw [mul_left_comm _ (↑((8 / 3 : ℝ) * y) : ℂ), integral_const_mul]
  have hf := Real.fourier_real_eq_integral_exp_smul
    (fun t => (gaussian (a * y * t) : ℂ)) x
  simp only [smul_eq_mul] at hf
  rw [← hf]
  have h := TauCeti.fourier_comp_smul (fun t => (gaussian t : ℂ)) (a * y) x
  have hg : 𝓕 (fun t => (gaussian t : ℂ)) =
      fun t => (gaussian t : ℂ) := by
    simp only [gaussian, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow]
    simpa only [mul_one, Complex.one_cpow, div_one, one_mul, neg_mul] using
      (fourier_gaussian_pi (b := 1) (by simp))
  rw [hg] at h
  simp only [Module.finrank_self, pow_one, smul_eq_mul, abs_of_pos hay, ← div_eq_inv_mul] at h
  rw [h, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp [ha.ne', hy₀.ne']

private theorem convolveAt_signedGaussianCoefficient (x : ℝ) :
    Factorization.Convolution.convolveAt (fun x y => y⁻¹ * signedGaussianCoefficient (x / y))
        positivityModelDensity x =
      ∫ y in inputInterval, (8 / 3 : ℝ) * signedGaussianCoefficient (x / y) := by
  rw [Factorization.Convolution.convolveAt]
  simp only [Factorization.Convolution.integrand, positivityModelDensity]
  simp_rw [← indicator_mul_right inputInterval
    (fun y => y⁻¹ * signedGaussianCoefficient (x / y)) (fun y => (8 / 3 : ℝ) * y)]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy₀ : y ≠ 0 := by linarith [hy.1]
    field_simp
  · intro y hy
    exact ⟨by linarith [hy.1], hy.2⟩

/-- The quasi-distribution of the model's equal-time profile equals the matching convolution,
with the regular coefficient evaluated at the ratio of momentum fractions. -/
theorem quasiDistribution_signedGaussianProfile {P : ℝ} (hP : P ≠ 0) (x : ℝ) :
    quasiDistribution P (signedGaussianProfile P) x =
      ↑(Factorization.Convolution.convolveAt
        (fun x y => y⁻¹ * signedGaussianCoefficient (x / y)) positivityModelDensity x) := by
  have hscale (t : ℝ) :
      P / (2 * Real.pi) * (2 * Real.pi / P * t) = t := by
    field_simp [hP, Real.pi_ne_zero]
  have hm : (fun t => signedGaussianProfile P ((2 * Real.pi / P) * t)) =
      (2 : ℂ) • gaussianMixture 2 - gaussianMixture (2⁻¹) := by
    funext t
    simp [signedGaussianProfile, hscale, smul_eq_mul]
  have h₁ : Integrable (gaussianMixture 2) :=
    (integrable_gaussianMixtureIntegrand (by norm_num)).integral_prod_left
  have h₂ : Integrable (gaussianMixture (2⁻¹)) :=
    (integrable_gaussianMixtureIntegrand (by norm_num)).integral_prod_left
  rw [quasiDistribution_def, hm, (h₁.smul (2 : ℂ)).fourier_sub h₂, Pi.sub_apply,
    Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_gaussianMixture (by norm_num : (0 : ℝ) < 2),
    fourier_gaussianMixture (by norm_num : (0 : ℝ) < 2⁻¹)]
  have hi {a : ℝ} (ha : 0 < a) : IntegrableOn
      (fun y : ℝ => (↑((8 / 3 : ℝ) / a * gaussian (x / (a * y))) : ℂ)) inputInterval := by
    have hc : ContinuousOn (fun y : ℝ => x / (a * y)) inputInterval :=
      continuousOn_const.div (by fun_prop) fun y hy =>
        (mul_pos ha (by linarith [hy.1])).ne'
    have h := continuous_gaussian.comp_continuousOn hc
    exact (by fun_prop : ContinuousOn _ inputInterval).integrableOn_Icc
  rw [convolveAt_signedGaussianCoefficient, ← integral_const_mul,
    ← integral_sub ((hi (by norm_num : (0 : ℝ) < 2)).const_mul _)
      (hi (by norm_num : (0 : ℝ) < 2⁻¹)), ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards with y
  have harg₁ : x / (2 * y) = (x / y) / 2 := by rw [div_div, mul_comm y]
  have harg₂ : x / (2⁻¹ * y) = 2 * (x / y) := by
    rw [div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm]
  rw [harg₁, harg₂]
  push_cast [signedGaussianCoefficient]
  ring

private theorem integrable_signedGaussianMatchingIntegrand :
    Integrable (fun p : ℝ × ℝ => (8 / 3 : ℝ) * signedGaussianCoefficient (p.1 / p.2))
      (volume.prod (volume.restrict inputInterval)) := by
  have hc : Continuous signedGaussianCoefficient := by
    unfold signedGaussianCoefficient
    have hg := continuous_gaussian
    fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => (8 / 3 : ℝ) *
      signedGaussianCoefficient (p.1 / p.2)) := by
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy₀ : y ≠ 0 := by linarith [hy.1]
    simp_rw [div_eq_inv_mul]
    exact (integrable_signedGaussianCoefficient.comp_mul_left' (inv_ne_zero hy₀)).const_mul _
  · have hb : IntegrableOn (fun y : ℝ => (8 / 3 : ℝ) * y *
        ∫ u, ‖signedGaussianCoefficient u‖) inputInterval :=
      (by fun_prop : Continuous _).integrableOn_Icc
    refine hb.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy₀ : 0 ≤ y := by linarith [hy.1]
    simp only [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3)]
    rw [integral_const_mul]
    simp_rw [div_eq_inv_mul]
    rw [Measure.integral_comp_inv_mul_left (fun u => ‖signedGaussianCoefficient u‖),
      abs_of_nonneg hy₀, smul_eq_mul, mul_assoc]

/-- Every model quasi-distribution with nonzero longitudinal momentum is integrable. -/
theorem integrable_quasiDistribution_signedGaussianProfile {P : ℝ} (hP : P ≠ 0) :
    Integrable (quasiDistribution P (signedGaussianProfile P)) := by
  have h := integrable_signedGaussianMatchingIntegrand.integral_prod_left.ofReal (𝕜 := ℂ)
  refine h.congr ?_
  exact ae_of_all _ fun x => by
    rw [quasiDistribution_signedGaussianProfile hP, convolveAt_signedGaussianCoefficient,
      RCLike.ofReal_eq_complex_ofReal]

/-- The signed matching model preserves the unit normalization of the light-cone input. -/
theorem integral_quasiDistribution_signedGaussianProfile {P : ℝ} (hP : P ≠ 0) :
    ∫ x, quasiDistribution P (signedGaussianProfile P) x = 1 := by
  simp_rw [quasiDistribution_signedGaussianProfile hP, convolveAt_signedGaussianCoefficient]
  rw [integral_complex_ofReal, integral_integral_swap integrable_signedGaussianMatchingIntegrand]
  have hslice (y : ℝ) : ∫ x, (8 / 3 : ℝ) * signedGaussianCoefficient (x / y) =
      (8 / 3 : ℝ) * |y| := by
    simp_rw [integral_const_mul, div_eq_inv_mul, Measure.integral_comp_inv_mul_left, smul_eq_mul,
      integral_signedGaussianCoefficient, mul_one]
  simp_rw [hslice]
  rw [← Complex.ofReal_one, Complex.ofReal_inj]
  calc
    _ = ∫ y in inputInterval, (8 / 3 : ℝ) * y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_of_nonneg (by linarith [hy.1])]
    _ = 1 := by
      simpa only [positivityModelDensity, integral_indicator measurableSet_Icc] using
        integral_positivityModelDensity

/-- The matching convolution is strictly negative at zero momentum fraction. -/
theorem convolveAt_signedGaussianCoefficient_zero :
    Factorization.Convolution.convolveAt (fun x y => y⁻¹ * signedGaussianCoefficient (x / y))
        positivityModelDensity 0 = -(4 / 3 : ℝ) := by
  rw [convolveAt_signedGaussianCoefficient]
  norm_num [setIntegral_const, measureReal_def, Real.volume_Icc]

/-- The normalized model quasi-distribution has value `-4/3` at zero for any nonzero momentum. -/
theorem quasiDistribution_signedGaussianProfile_zero {P : ℝ} (hP : P ≠ 0) :
    quasiDistribution P (signedGaussianProfile P) 0 = -(4 / 3 : ℂ) := by
  rw [quasiDistribution_signedGaussianProfile hP, convolveAt_signedGaussianCoefficient_zero]
  push_cast
  rfl

/-- The model quasi-distribution is negative on a neighborhood of zero momentum fraction. -/
theorem eventually_re_quasiDistribution_signedGaussianProfile_neg {P : ℝ} (hP : P ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (quasiDistribution P (signedGaussianProfile P) x).re < 0 := by
  have hc : ContinuousAt (fun x => (quasiDistribution P (signedGaussianProfile P) x).re) 0 :=
    (Complex.continuous_re.comp continuous_quasiDistribution).continuousAt
  refine hc.eventually_lt continuousAt_const ?_
  simp only [quasiDistribution_signedGaussianProfile_zero hP]
  norm_num [Complex.div_re]

end EpsilonEridani.QFT.Lattice.Quasi
