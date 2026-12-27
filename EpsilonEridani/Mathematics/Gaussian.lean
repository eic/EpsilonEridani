/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Normalised isotropic Gaussians

On `ℝ`, the complex-valued Gaussian `exp(-π x²)` is its own Fourier transform
(by Mathlib's `fourier_gaussian_pi` at unit scale). The dilation formula `fourier_gaussian_comp_mul`
uses the Fourier scaling convention of `TauCeti.fourier_comp_smul`.

The centred isotropic Gaussian density on a finite-dimensional real inner product space `V`,
`isotropicDensity m R x = m (π R²)^{-n/2} exp(-‖x‖²/R²)` with `n = finrank ℝ V`, normalised to
integral `m` against Lebesgue measure when `R ≠ 0` (`integral_isotropicDensity`) and integrable
for every range `R` (`integrable_isotropicDensity`). For non-negative mass it does not increase
with the distance from the origin (`isotropicDensity_le_of_norm_le`). It is `m` times TauCeti's
heat kernel `TauCeti.heatKernel` at time `R² / 4`, whose normalisation it inherits.

On the Euclidean plane, `gaussianProfile w y = exp (-‖y‖ ^ 2 / (2 * w ^ 2)) / (2 * π * w ^ 2)`
is the unit-mass Gaussian parametrised by its width `w`, normalised to unit integral when
`w ≠ 0` (for `w = 0` the profile is identically zero); it is `isotropicDensity 1 (√2 * w)`
(`gaussianProfile_eq_isotropicDensity`). `integral_exp_neg_mul_sq_norm_plane` computes the
Gaussian integral `∫ exp (-b ‖y‖²) = π / b` on the plane, from which
`integral_gaussianProfile_mul_gaussianProfile` computes the overlap of two profiles.

On the product `ℝ × V`, which carries the maximum norm, `prodGaussian b s` is the Gaussian
`exp (-b (s.1 ^ 2 + ‖s.2‖ ^ 2))` of the Euclidean norm, not normalised;
`integral_cexp_mul_prodGaussian` is its Fourier transform.

Gaussians of this shape are the standard model of a smooth localised profile: in parton physics
they model transverse profiles, from the transverse separation of two partons in a hadron to the
transverse-momentum dependence of TMDs, and in nuclear physics the Gaussian nuclear density.
-/

public section

noncomputable section

open MeasureTheory Real

namespace EpsilonEridani
namespace Gaussian

open scoped FourierTransform in
/-- The Fourier transform of `t ↦ exp(-π (c t)²)` at `x` is
`|c|⁻¹ exp(-π (x / c)²)` for any real scale `c`. At zero scale the transform is zero
under the Bochner integral convention. -/
theorem fourier_gaussian_comp_mul (c x : ℝ) :
    𝓕 (fun t : ℝ => (Real.exp (-π * (c * t) ^ 2) : ℂ)) x =
      (↑(|c|⁻¹ * Real.exp (-π * (x / c) ^ 2)) : ℂ) := by
  have hg : 𝓕 (fun t : ℝ => (Real.exp (-π * t ^ 2) : ℂ)) =
      fun t : ℝ => (Real.exp (-π * t ^ 2) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      mul_one, Complex.one_cpow, div_one, one_mul] using
      (fourier_gaussian_pi (b := 1) (by simp))
  have h := TauCeti.fourier_comp_smul (fun t : ℝ => (Real.exp (-π * t ^ 2) : ℂ)) c x
  rw [hg] at h
  simpa only [smul_eq_mul, Module.finrank_self, pow_one, div_eq_inv_mul,
    Complex.real_smul, Complex.ofReal_mul] using h

section Density

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The centred isotropic Gaussian of range `R` and mass `m` on `V`,
`m (π R²)^{-n/2} exp(-‖x‖²/R²)` with `n = finrank ℝ V`: `m` times the heat kernel at time
`R² / 4`. For `R ≠ 0` it integrates to `m` (`integral_isotropicDensity`). -/
def isotropicDensity (m R : ℝ) (x : V) : ℝ :=
  m * TauCeti.heatKernel (R ^ 2 / 4) x

theorem isotropicDensity_def (m R : ℝ) (x : V) :
    isotropicDensity m R x = m * TauCeti.heatKernel (R ^ 2 / 4) x :=
  (rfl)

/-- The closed form of the Gaussian density, `m (π R²)^{-n/2} exp(-‖x‖²/R²)` with
`n = finrank ℝ V`. -/
theorem isotropicDensity_apply (m R : ℝ) (x : V) :
    isotropicDensity m R x =
      m * (π * R ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) * exp (-‖x‖ ^ 2 / R ^ 2) := by
  have h₁ : 4 * π * (R ^ 2 / 4) = π * R ^ 2 := by ring
  have h₂ : 4 * (R ^ 2 / 4) = R ^ 2 := by ring
  rw [isotropicDensity_def, TauCeti.heatKernel_apply, h₁, h₂, mul_assoc]

theorem isotropicDensity_nonneg {m : ℝ} (hm : 0 ≤ m) (R : ℝ) (x : V) :
    0 ≤ isotropicDensity m R x := by
  rw [isotropicDensity_apply]
  positivity

/-- For non-negative mass, the Gaussian density does not increase with the norm: it is a
non-increasing function of the distance from the origin. -/
theorem isotropicDensity_le_of_norm_le {m : ℝ} (hm : 0 ≤ m) (R : ℝ) ⦃x y : V⦄ (h : ‖x‖ ≤ ‖y‖) :
    isotropicDensity m R y ≤ isotropicDensity m R x := by
  rw [isotropicDensity_apply, isotropicDensity_apply]
  gcongr

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The Gaussian density of range `R ≠ 0` integrates to its mass `m`. -/
@[simp]
theorem integral_isotropicDensity (m : ℝ) {R : ℝ} (hR : R ≠ 0) :
    ∫ x : V, isotropicDensity m R x = m := by
  simp only [isotropicDensity_def, integral_const_mul,
    TauCeti.integral_heatKernel (by positivity : 0 < R ^ 2 / 4), mul_one]

/-- The Gaussian density is integrable, for every range `R`. -/
@[fun_prop]
theorem integrable_isotropicDensity (m R : ℝ) : Integrable (isotropicDensity (V := V) m R) := by
  rcases eq_or_ne R 0 with rfl | hR
  · rcases eq_or_ne (Module.finrank ℝ V) 0 with hV | hV
    · -- On the zero space every function is integrable: the space is a point of finite volume.
      have : Subsingleton V := Module.finrank_zero_iff.1 hV
      exact Integrable.of_subsingleton
    · -- In positive dimension the density of range `0` vanishes: `0 ^ (-n / 2) = 0`.
      have hV' : (-(Module.finrank ℝ V : ℝ) / 2) ≠ 0 := by
        simp [hV]
      refine (integrable_zero V ℝ volume).congr (.of_forall fun x => ?_)
      simp [isotropicDensity_apply, zero_rpow hV']
  · exact (TauCeti.integrable_heatKernel (by positivity : 0 < R ^ 2 / 4)).const_mul m

end Density

/-- The Gaussian of width `w` on the Euclidean plane, the unit-mass Gaussian density of range
`√2 * w`: `G(y) = exp(-‖y‖ ^ 2 / (2 * w ^ 2)) / (2 * π * w ^ 2)` (`gaussianProfile_apply`),
normalised to unit integral when `w ≠ 0` (`integral_gaussianProfile_eq_one`). -/
def gaussianProfile (w : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  isotropicDensity 1 (√2 * w) y

/-- The Gaussian profile of width `w` is the unit-mass Gaussian density of range `√2 * w`. -/
theorem gaussianProfile_eq_isotropicDensity (w : ℝ) :
    gaussianProfile w = isotropicDensity 1 (√2 * w) :=
  (rfl)

/-- The closed form of the Gaussian profile of width `w`. -/
theorem gaussianProfile_apply (w : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gaussianProfile w y = (2 * π * w ^ 2)⁻¹ * exp (-‖y‖ ^ 2 / (2 * w ^ 2)) := by
  -- On the plane `n = 2`, so the normalisation `(π R²)^{-n/2}` is `(2π w²)⁻¹` at `R = √2 w`.
  have hn : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [gaussianProfile, isotropicDensity_apply, finrank_euclideanSpace_fin, hn, rpow_neg_one,
    mul_pow, sq_sqrt zero_le_two]
  ring

/-- The Gaussian profile of width `0` is identically zero, since `(2 * π * 0 ^ 2)⁻¹ = 0`. -/
@[simp]
theorem gaussianProfile_zero : gaussianProfile 0 = 0 := by
  ext y
  simp [gaussianProfile_apply]

theorem gaussianProfile_nonneg (w : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ gaussianProfile w y :=
  isotropicDensity_nonneg zero_le_one _ y

/-- The Gaussian integral on the plane: `∫ exp (-b ‖y‖²) dy = π / b` for `0 < b`. -/
theorem integral_exp_neg_mul_sq_norm_plane {b : ℝ} (hb : 0 < b) :
    ∫ y : EuclideanSpace ℝ (Fin 2), exp (-b * ‖y‖ ^ 2) = π / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  norm_num [finrank_euclideanSpace_fin]

/-- The Gaussian profile is normalised. -/
@[simp]
theorem integral_gaussianProfile_eq_one {w : ℝ} (hw : w ≠ 0) :
    ∫ y, gaussianProfile w y = 1 := by
  rw [gaussianProfile_eq_isotropicDensity, integral_isotropicDensity _ (by positivity)]

/-- The Gaussian profile is integrable. -/
@[fun_prop]
theorem integrable_gaussianProfile (w : ℝ) : Integrable (gaussianProfile w) := by
  rw [gaussianProfile_eq_isotropicDensity]
  exact integrable_isotropicDensity _ _

/-- The overlap of two Gaussian profiles of widths `w` and `w'` is the Gaussian density of width
`√(w² + w'²)` at the origin, `∫ G_w G_w' = (2π (w² + w'²))⁻¹`. -/
theorem integral_gaussianProfile_mul_gaussianProfile {w w' : ℝ} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ∫ y, gaussianProfile w y * gaussianProfile w' y = (2 * π * (w ^ 2 + w' ^ 2))⁻¹ := by
  have hb : 0 < (2 * w ^ 2)⁻¹ + (2 * w' ^ 2)⁻¹ := by positivity
  have : (fun y => gaussianProfile w y * gaussianProfile w' y) =
      fun y : EuclideanSpace ℝ (Fin 2) => ((2 * π * w ^ 2)⁻¹ * (2 * π * w' ^ 2)⁻¹) *
        exp (-((2 * w ^ 2)⁻¹ + (2 * w' ^ 2)⁻¹) * ‖y‖ ^ 2) := by
    ext y
    rw [gaussianProfile_apply, gaussianProfile_apply, mul_mul_mul_comm, ← exp_add]
    congr 2
    ring
  rw [this, integral_const_mul, integral_exp_neg_mul_sq_norm_plane hb]
  field_simp
  ring

section Prod

variable {V : Type*} [NormedAddCommGroup V]

/-- The Gaussian `exp (-b (s.1 ^ 2 + ‖s.2‖ ^ 2))` on the product `ℝ × V`. -/
def prodGaussian (b : ℝ) (s : ℝ × V) : ℝ := exp (-b * (s.1 ^ 2 + ‖s.2‖ ^ 2))

theorem prodGaussian_apply (b : ℝ) (s : ℝ × V) :
    prodGaussian b s = exp (-b * (s.1 ^ 2 + ‖s.2‖ ^ 2)) := (rfl)

theorem prodGaussian_pos (b : ℝ) (s : ℝ × V) : 0 < prodGaussian b s := exp_pos _

theorem prodGaussian_nonneg (b : ℝ) (s : ℝ × V) : 0 ≤ prodGaussian b s := (prodGaussian_pos b s).le

@[fun_prop]
theorem continuous_prodGaussian (b : ℝ) : Continuous (prodGaussian (V := V) b) := by
  unfold prodGaussian; fun_prop

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ}

/-- The Fourier transform of the Gaussian on `ℝ × V`. -/
theorem integral_cexp_mul_prodGaussian (hb : 0 < b) (w : ℝ × V) :
    ∫ z : ℝ × V, Complex.exp (↑(w.1 * z.1 + inner ℝ w.2 z.2) * Complex.I) * (prodGaussian b z : ℂ) =
      (π / b : ℂ) ^ ((Module.finrank ℝ V + 1) / 2 : ℂ) * (prodGaussian (4 * b)⁻¹ w : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    Complex.I (WithLp.toLp 2 w)
  have hn (v : ℝ × V) : ‖WithLp.toLp 2 v‖ ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hr : Module.finrank ℝ (WithLp 2 (ℝ × V)) = Module.finrank ℝ V + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × V)).finrank_eq]; simp [add_comm]
  rw [← (WithLp.volume_preserving_toLp ℝ V).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding, hr] at h
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [prodGaussian, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.ofReal_pow, hn]
    congr 1
    simp [WithLp.prod_inner_apply]
    ring
  · simp only [prodGaussian, Complex.ofReal_exp, ← Complex.ofReal_pow, hn]
    congr 2
    · simp
    · simp; field_simp; ring

theorem integral_prodGaussian (hb : 0 < b) :
    (∫ z : ℝ × V, (prodGaussian b z : ℂ)) =
      (π / b : ℂ) ^ ((Module.finrank ℝ V + 1) / 2 : ℂ) := by
  have h := integral_cexp_mul_prodGaussian (V := V) hb 0
  simpa [prodGaussian] using h

theorem integrable_prodGaussian (hb : 0 < b) : Integrable (prodGaussian (V := V) b) := by
  by_contra h
  have h1 := integral_prodGaussian (V := V) hb
  rw [integral_complex_ofReal, integral_undef h] at h1
  rw [Complex.ofReal_zero, eq_comm, Complex.cpow_eq_zero_iff] at h1
  simp [pi_ne_zero, hb.ne'] at h1

end Prod

end Gaussian
end EpsilonEridani
