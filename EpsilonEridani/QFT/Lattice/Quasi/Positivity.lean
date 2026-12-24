/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Collinear
public import EpsilonEridani.QFT.Lattice.Quasi.Basic
public import EpsilonEridani.Particles.Parton.PDF.Positivity
import EpsilonEridani.Mathematics.Analysis.Fourier.Integral
import EpsilonEridani.Mathematics.Gaussian
import TauCeti.Analysis.Fourier.Continuous

/-!
# Failure of positivity for quasi-distribution matching

A unit-integral, signed Gaussian coefficient gives a model matching convolution with a negative
quasi-distribution at zero momentum fraction. The input is a nonnegative, unit-integral density
supported on `[1/2, 1]`, realized as a PDF induced by a diagonal spin-density family.
The equal-time profile is an explicit Gaussian mixture whose Fourier
transform realizes the convolution at every nonzero longitudinal momentum.

The regular scaling kernel uses the `1/y` Jacobian of the matching convention in
X. Ji et al., *Large-momentum effective theory*, Rev. Mod. Phys. 93 (2021) 035005, Section III.
The coefficient here is a mathematical model. Its signed output shows why input positivity and
the number sum rule alone give no positivity theorem.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Quasi

open MeasureTheory Set
open Particles.Parton.PDF (SpinDensity pdfOfSpinDensity)
open Factorization.Convolution (Kernel convolveAt scalingKernel scalingKernel_apply
  integrable_convolveAt_scalingKernel integral_convolveAt_scalingKernel)
open scoped FourierTransform Topology

namespace PositivityCounterexample

private def gaussian (t : ℝ) : ℝ := Real.exp (-Real.pi * t ^ 2)

private theorem gaussian_pos (t : ℝ) : 0 < gaussian t := Real.exp_pos _

private theorem integrable_gaussian : Integrable gaussian :=
  integrable_exp_neg_mul_sq Real.pi_pos

@[fun_prop]
private theorem continuous_gaussian : Continuous gaussian := by
  unfold gaussian
  fun_prop

/-- The normalized light-cone model density, proportional to the momentum fraction on
`[1/2, 1]`. -/
def density : ℝ → ℝ :=
  (Icc (1 / 2 : ℝ) 1).indicator (fun y => (8 / 3) * y)

/-- The model density in pointwise form. -/
theorem density_apply (y : ℝ) :
    density y = if y ∈ Icc (1 / 2 : ℝ) 1 then (8 / 3) * y else 0 := by
  classical
  exact indicator_apply _ _ _

/-- The light-cone model density is nonnegative. -/
theorem density_nonneg (y : ℝ) : 0 ≤ density y := by
  rw [density_apply]
  split_ifs with hy
  · have := hy.1
    positivity
  · exact le_rfl

/-- The light-cone model density vanishes outside the physical momentum-fraction interval. -/
theorem density_eq_zero_of_notMem_Icc {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) : density y = 0 := by
  rw [density_apply, ite_eq_right]
  exact fun hy' => hy ⟨by linarith [hy'.1], hy'.2⟩

/-- The light-cone model density is Lebesgue integrable. -/
theorem integrable_density : Integrable density := by
  rw [density, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous (fun y : ℝ => (8 / 3) * y)).integrableOn_Icc

/-- The light-cone model density has integral one. -/
theorem integral_density : ∫ y, density y = 1 := by
  rw [density, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

-- As in `PDF.modelSpinDensity`, each helicity-diagonal entry carries half the unpolarized density.
private def spinDensity : Unit → ℝ → ℝ → SpinDensity := fun _ y _ =>
  { mat := Matrix.diagonal fun _ => density y / 2
    posSemidef := Matrix.PosSemidef.diagonal fun _ => div_nonneg (density_nonneg y) (by norm_num) }

private theorem pdfOfSpinDensity_spinDensity (y : ℝ) :
    pdfOfSpinDensity spinDensity () y 1 = density y := by
  simp only [Particles.Parton.PDF.pdfOfSpinDensity_apply, Particles.Parton.PDF.f1_def,
    spinDensity, Matrix.diagonal_apply_eq]
  ring

/-- The signed model matching coefficient, the difference of two Gaussians of different widths. -/
def coefficient (u : ℝ) : ℝ := gaussian (u / 2) - 2 * gaussian (2 * u)

/-- The model's matching coefficient in terms of its two Gaussian contributions. -/
theorem coefficient_apply (u : ℝ) :
    coefficient u =
      Real.exp (-Real.pi * (u / 2) ^ 2) - 2 * Real.exp (-Real.pi * (2 * u) ^ 2) := (rfl)

/-- The signed coefficient is negative at zero momentum-fraction ratio. -/
@[simp]
theorem coefficient_apply_zero : coefficient 0 = -1 := by
  norm_num [coefficient_apply]

/-- The signed model coefficient is continuous on the real line of momentum-fraction ratios. -/
@[fun_prop]
theorem continuous_coefficient : Continuous coefficient := by
  unfold coefficient
  fun_prop

private theorem integrable_scaledGaussians :
    Integrable (fun u : ℝ => gaussian (2⁻¹ * u)) ∧
      Integrable (fun u : ℝ => 2 * gaussian (2 * u)) :=
  ⟨integrable_gaussian.comp_mul_left' (by norm_num),
    (integrable_gaussian.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2⟩

/-- The regular model coefficient is Lebesgue integrable. -/
theorem integrable_coefficient : Integrable coefficient := by
  unfold coefficient
  simp_rw [div_eq_inv_mul]
  exact integrable_scaledGaussians.1.sub integrable_scaledGaussians.2

/-- The signed coefficient has integral one on the real line of momentum-fraction ratios. -/
theorem integral_coefficient : ∫ u, coefficient u = 1 := by
  simp_rw [coefficient, div_eq_inv_mul]
  rw [integral_sub integrable_scaledGaussians.1 integrable_scaledGaussians.2, integral_const_mul,
    Measure.integral_comp_mul_left, Measure.integral_comp_mul_left]
  have hg : ∫ u, gaussian u = 1 := by
    simp only [gaussian]
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  norm_num [hg]

/-- The signed model matching kernel includes the `1/y` scaling Jacobian. -/
def kernel : Kernel := scalingKernel coefficient

/-- The model kernel in terms of its coefficient and the momentum fractions. -/
@[simp]
theorem kernel_apply (x y : ℝ) : kernel x y = y⁻¹ * coefficient (x / y) :=
  scalingKernel_apply coefficient x y

private def gaussianMixture (a t : ℝ) : ℂ :=
  ∫ y in Icc (1 / 2 : ℝ) 1, (↑((8 / 3 : ℝ) * y) : ℂ) * (gaussian (a * y * t) : ℂ)

/-- Equal-time Gaussian mixture for the signed matching model. The two widths are applied to
the dimensionless separation `y P z / (2π)` at input momentum fraction `y`. -/
def profile (P z : ℝ) : ℂ :=
  2 * gaussianMixture 2 (P / (2 * Real.pi) * z) -
    gaussianMixture (2⁻¹) (P / (2 * Real.pi) * z)

/-- The profile is a difference of two Gaussian mixtures over the support of the input density. -/
theorem profile_def (P z : ℝ) :
    profile P z =
      2 * (∫ y in Icc (1 / 2 : ℝ) 1, (↑((8 / 3 : ℝ) * y) : ℂ) *
        Complex.ofReal (Real.exp (-Real.pi * (2 * y * (P / (2 * Real.pi) * z)) ^ 2))) -
      (∫ y in Icc (1 / 2 : ℝ) 1, (↑((8 / 3 : ℝ) * y) : ℂ) *
        Complex.ofReal (Real.exp (-Real.pi * (2⁻¹ * y * (P / (2 * Real.pi) * z)) ^ 2))) := (rfl)

private theorem integrable_gaussianMixtureIntegrand {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ => (↑((8 / 3 : ℝ) * p.2) : ℂ) *
      (gaussian (a * p.2 * p.1) : ℂ)) (volume.prod (volume.restrict (Icc (1 / 2 : ℝ) 1))) := by
  have hdom := (integrable_gaussian.comp_mul_left' (by positivity : a / 2 ≠ 0)).mul_prod
    (integrable_const (8 / 3 : ℝ) :
      Integrable (fun _ : ℝ => (8 / 3 : ℝ)) (volume.restrict (Icc (1 / 2 : ℝ) 1)))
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
      abs_of_pos (gaussian_pos (a * y * t))]
    calc
      _ ≤ (8 / 3 : ℝ) * gaussian (a / 2 * t) :=
        mul_le_mul hweight hgauss (gaussian_pos _).le (by norm_num)
      _ = _ := mul_comm _ _
  · exact measurableSet_le
      (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

private theorem integrable_gaussianMixture {a : ℝ} (ha : 0 < a) :
    Integrable (gaussianMixture a) :=
  (integrable_gaussianMixtureIntegrand ha).integral_prod_left

@[fun_prop]
private theorem continuous_gaussianMixture (a : ℝ) : Continuous (gaussianMixture a) :=
  continuous_parametric_integral_of_continuous
    (f := fun t y : ℝ => (↑((8 / 3 : ℝ) * y) : ℂ) * (gaussian (a * y * t) : ℂ))
    (by fun_prop) isCompact_Icc

private theorem fourier_gaussianMixture {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕 (gaussianMixture a) x =
      ∫ y in Icc (1 / 2 : ℝ) 1, (↑((8 / 3 : ℝ) / a * gaussian (x / (a * y))) : ℂ) := by
  unfold gaussianMixture
  rw [fourier_integral_comm (integrable_gaussianMixtureIntegrand ha) x]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy₀ : 0 < y := by linarith [hy.1]
  have hay : 0 < a * y := mul_pos ha hy₀
  have hscalar : (fun t => (↑((8 / 3 : ℝ) * y) : ℂ) * (gaussian (a * y * t) : ℂ)) =
      (↑((8 / 3 : ℝ) * y) : ℂ) • (fun t => (gaussian (a * y * t) : ℂ)) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hscalar, Real.fourier_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul, gaussian]
  rw [Gaussian.fourier_gaussian_comp_mul, abs_of_pos hay, ← Complex.ofReal_mul]
  congr 1
  field_simp [ha.ne', hy₀.ne']

/-- The model density cancels the scaling Jacobian on the interval `[1/2,1]`. -/
theorem convolveAt_kernel_density (x : ℝ) :
    convolveAt kernel density x =
      ∫ y in Icc (1 / 2 : ℝ) 1, (8 / 3 : ℝ) * coefficient (x / y) := by
  rw [Factorization.Convolution.convolveAt]
  simp only [Factorization.Convolution.integrand, density]
  simp_rw [← indicator_mul_right (Icc (1 / 2 : ℝ) 1) (kernel x) (fun y => (8 / 3 : ℝ) * y)]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy₀ : y ≠ 0 := by linarith [hy.1]
    rw [kernel_apply]
    field_simp
  · intro y hy
    exact ⟨by linarith [hy.1], hy.2⟩

private theorem integrableOn_fourier_gaussianMixtureIntegrand {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun y : ℝ => (↑((8 / 3 : ℝ) / a * gaussian (x / (a * y))) : ℂ))
      (Icc (1 / 2 : ℝ) 1) := by
  have hc : ContinuousOn (fun y : ℝ => x / (a * y)) (Icc (1 / 2 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) fun y hy =>
      (mul_pos ha (by linarith [hy.1])).ne'
  exact (by fun_prop : ContinuousOn _ (Icc (1 / 2 : ℝ) 1)).integrableOn_Icc

/-- The quasi-distribution of the model's equal-time profile equals the matching convolution,
with the regular coefficient evaluated at the ratio of momentum fractions. -/
theorem quasiDistribution_profile {P : ℝ} (hP : P ≠ 0) (x : ℝ) :
    quasiDistribution P (profile P) x = ↑(convolveAt kernel density x) := by
  have hscale (t : ℝ) :
      P / (2 * Real.pi) * (2 * Real.pi / P * t) = t := by
    field_simp [hP, Real.pi_ne_zero]
  have hm : (fun t => profile P ((2 * Real.pi / P) * t)) =
      (2 : ℂ) • gaussianMixture 2 - gaussianMixture (2⁻¹) := by
    funext t
    simp [profile, hscale, smul_eq_mul]
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  rw [quasiDistribution_def, hm, ((integrable_gaussianMixture h₂).smul (2 : ℂ)).fourier_sub
    (integrable_gaussianMixture hhalf), Real.fourier_const_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fourier_gaussianMixture h₂,
    fourier_gaussianMixture hhalf]
  rw [convolveAt_kernel_density, ← integral_const_mul,
    ← integral_sub ((integrableOn_fourier_gaussianMixtureIntegrand h₂ x).const_mul _)
      (integrableOn_fourier_gaussianMixtureIntegrand hhalf x), ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards with y
  have harg₁ : x / (2 * y) = (x / y) / 2 := by ring
  have harg₂ : x / (2⁻¹ * y) = 2 * (x / y) := by ring
  rw [harg₁, harg₂]
  push_cast [coefficient]
  ring

/-- The matching convolution of the model density with the signed kernel has integral one. -/
theorem integral_convolveAt_kernel_density : ∫ x, convolveAt kernel density x = 1 := by
  rw [kernel, integral_convolveAt_scalingKernel integrable_coefficient
    integrable_density.integrableOn, integral_coefficient, one_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => density_eq_zero_of_notMem_Icc,
    integral_density]

/-- Every model quasi-distribution with nonzero longitudinal momentum is integrable. -/
theorem integrable_quasiDistribution_profile {P : ℝ} (hP : P ≠ 0) :
    Integrable (quasiDistribution P (profile P)) := by
  have h : Integrable (convolveAt kernel density) :=
    integrable_convolveAt_scalingKernel integrable_coefficient integrable_density.integrableOn
  exact (h.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun x => by
    rw [quasiDistribution_profile hP, RCLike.ofReal_eq_complex_ofReal])

/-- The model's equal-time profile is integrable at nonzero longitudinal momentum. -/
theorem integrable_profile {P : ℝ} (hP : P ≠ 0) : Integrable (profile P) := by
  have hscale : P / (2 * Real.pi) ≠ 0 := div_ne_zero hP (by positivity)
  unfold profile
  exact (((integrable_gaussianMixture (by norm_num : (0 : ℝ) < 2)).comp_mul_left' hscale).const_mul
    2).sub ((integrable_gaussianMixture (by norm_num : (0 : ℝ) < 2⁻¹)).comp_mul_left' hscale)

/-- The model's equal-time profile has unit value at zero separation. -/
@[simp]
theorem profile_apply_zero (P : ℝ) : profile P 0 = 1 := by
  have hd : ∫ y in Icc (1 / 2 : ℝ) 1, (8 / 3 : ℝ) * y = 1 := by
    simpa only [density, integral_indicator measurableSet_Icc] using integral_density
  have hm (a : ℝ) : gaussianMixture a 0 = 1 := by
    simp only [gaussianMixture, mul_zero, gaussian, pow_two, Real.exp_zero, Complex.ofReal_one,
      mul_one, integral_complex_ofReal, hd]
  norm_num [profile, hm]

/-- The model's equal-time profile is continuous in the separation. -/
@[fun_prop]
theorem continuous_profile (P : ℝ) : Continuous (profile P) := by
  unfold profile
  fun_prop

/-- The signed matching model preserves the unit normalization of the light-cone input. -/
theorem integral_quasiDistribution_profile {P : ℝ} (hP : P ≠ 0) :
    ∫ x, quasiDistribution P (profile P) x = 1 := by
  rw [integral_quasiDistribution hP (integrable_profile hP)
    (integrable_quasiDistribution_profile hP) (continuous_profile P).continuousAt,
    profile_apply_zero]

/-- The matching convolution is strictly negative at zero momentum fraction. -/
theorem convolveAt_kernel_density_apply_zero :
    convolveAt kernel density 0 = -(4 / 3 : ℝ) := by
  rw [convolveAt_kernel_density]
  norm_num [setIntegral_const, measureReal_def, Real.volume_Icc]

/-- The normalized model quasi-distribution has value `-4/3` at zero for any nonzero momentum. -/
theorem quasiDistribution_profile_apply_zero {P : ℝ} (hP : P ≠ 0) :
    quasiDistribution P (profile P) 0 = -(4 / 3 : ℂ) := by
  rw [quasiDistribution_profile hP, convolveAt_kernel_density_apply_zero]
  push_cast
  norm_num

/-- The model quasi-distribution is negative on a neighborhood of zero momentum fraction. -/
theorem eventually_re_quasiDistribution_profile_neg {P : ℝ} (hP : P ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (quasiDistribution P (profile P) x).re < 0 := by
  have hc : ContinuousAt (fun x => (quasiDistribution P (profile P) x).re) 0 :=
    (Complex.continuous_re.comp continuous_quasiDistribution).continuousAt
  refine hc.eventually_lt continuousAt_const ?_
  simp only [quasiDistribution_profile_apply_zero hP]
  norm_num [Complex.div_re]

end PositivityCounterexample

/-- A scaling convolution with an integrable unit-normalized matching coefficient and a
nonnegative unit-normalized input supported on `[0,1]` can have a negative output despite
preserving the unit integral. -/
theorem exists_nonneg_convolveAt_neg :
    ∃ (C f : ℝ → ℝ), Integrable C ∧ (∫ u, C u) = 1 ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y, y < 0 ∨ 1 < y → f y = 0) ∧ (∫ y, f y) = 1 ∧
      (∫ x, convolveAt (scalingKernel C) f x) = 1 ∧
      ∃ x, convolveAt (scalingKernel C) f x < 0 := by
  open PositivityCounterexample in
  refine ⟨coefficient, density, integrable_coefficient, integral_coefficient, density_nonneg,
    fun y hy => density_eq_zero_of_notMem_Icc (fun hm => hy.elim
      (not_lt_of_ge hm.1) (not_lt_of_ge hm.2)), integral_density,
    integral_convolveAt_kernel_density, 0, ?_⟩
  rw [← kernel, convolveAt_kernel_density_apply_zero]
  norm_num

/-- At every nonzero longitudinal momentum, a normalized quasi-distribution can be negative
even when it matches a nonnegative, unit-normalized light-cone PDF supported on `[0,1]`.
The PDF is induced by a positive-semidefinite spin-density family, and the matching coefficient
is integrable and unit-normalized. -/
theorem exists_re_quasiDistribution_neg {P : ℝ} (hP : P ≠ 0) :
    ∃ (m : ℝ → ℂ) (C : ℝ → ℝ) (ρ : Unit → ℝ → ℝ → SpinDensity),
      let f := fun y => pdfOfSpinDensity ρ () y 1
      Integrable C ∧ (∫ u, C u) = 1 ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y, y < 0 ∨ 1 < y → f y = 0) ∧ (∫ y, f y) = 1 ∧
      (∀ x, quasiDistribution P m x = ↑(convolveAt (scalingKernel C) f x)) ∧
      (∫ x, quasiDistribution P m x) = 1 ∧ ∃ x, (quasiDistribution P m x).re < 0 := by
  open PositivityCounterexample in
  refine ⟨profile P, coefficient, spinDensity, integrable_coefficient, integral_coefficient,
    fun y => Particles.Parton.PDF.pdfOfSpinDensity_nonneg spinDensity () y 1, ?_⟩
  simp only [pdfOfSpinDensity_spinDensity]
  refine ⟨fun y hy => density_eq_zero_of_notMem_Icc (fun hm => hy.elim
      (not_lt_of_ge hm.1) (not_lt_of_ge hm.2)), integral_density,
    quasiDistribution_profile hP, integral_quasiDistribution_profile hP, 0, ?_⟩
  rw [quasiDistribution_profile_apply_zero hP]
  norm_num [Complex.div_re]

end EpsilonEridani.QFT.Lattice.Quasi
