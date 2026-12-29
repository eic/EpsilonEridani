/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.Addition
public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.LegendreIntegral
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Plane-wave coefficients on the two-sphere

The Funk–Hecke formula diagonalizes a continuous kernel of the form `f(⟪x,y⟫)` on the real
spherical harmonics. The spherical harmonic addition theorem gives the formula for a Legendre
polynomial kernel. Polynomial density then gives it for continuous profiles.

For the complex plane wave the eigenvalue is the sphere area times `i^l j_l(k)`, by the
Legendre integral representation of the spherical Bessel function (NIST DLMF 10.54.2).
This is the angular integral in the three-dimensional Fourier transform of a partial wave.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Chapter IV, §2.
* [NIST DLMF, §10.54](https://dlmf.nist.gov/10.54).
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace EpsilonEridani

open EpsilonEridani.Polynomial

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : V) 1
local notation "J" => Icc (-1 : ℝ) 1

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The dot product of two unit directions, valued in the interval of a zonal profile. -/
private noncomputable def angularInner (x : 𝕊) : C(𝕊, J) :=
  ⟨fun y ↦ ⟨⟪(x : V), (y : V)⟫_ℝ,
    real_inner_mem_Icc_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)⟩,
    (by fun_prop : Continuous fun y : 𝕊 ↦ ⟪(x : V), (y : V)⟫_ℝ).subtype_mk _⟩

attribute [local instance] Measure.Subtype.measureSpace

local instance : IsFiniteMeasure (volume : Measure J) :=
  Measure.isFiniteMeasure_comap_subtypeVal (μ := volume) (s := J)

/-- The Funk–Hecke identity for a single Legendre polynomial kernel. -/
private theorem integral_legendre_eval_angularInner_mul_sphericalHarmonic (n l : ℕ)
    {Y : C(𝕊, ℝ)}
    (hY : ContinuousMap.toLp 2 μ.toSphere ℝ Y ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) :
    ∫ y, (legendre n).eval (angularInner x y : ℝ) * Y y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * Y x) *
        ∫ t : J, (legendre n).eval (t : ℝ) * (legendre l).eval (t : ℝ) := by
  calc
    _ = (μ.toSphere.real univ / (2 * n + 1)) *
        ∫ y, sphericalHarmonicKernel μ n x y * Y y ∂μ.toSphere := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have h := legendre_eval_inner_eq_sphereMeasure_div_mul_sphericalHarmonicKernel μ n x y
      simpa only [angularInner, ContinuousMap.coe_mk, mul_assoc] using
        congrArg (fun a : ℝ ↦ a * Y y) h
    _ = _ := by
      rw [integral_subtype measurableSet_Icc (fun t ↦
        (legendre n).eval t * (legendre l).eval t), setIntegral_Icc_legendre_mul_legendre]
      by_cases hnl : n = l
      · subst n
        rw [integral_sphericalHarmonicKernel_mul_of_mem hY x, ite_eq_left rfl]
        ring
      · rw [integral_sphericalHarmonicKernel_mul_of_mem_orthogonal
          ((isOrtho_sphericalHarmonicSubmodule hnl).ge hY) x]
        simp [hnl]

private theorem integral_comp_angularInner_mul_sphericalHarmonic (l : ℕ)
    {Y : C(𝕊, ℝ)}
    (hY : ContinuousMap.toLp 2 μ.toSphere ℝ Y ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) (f : C(J, ℝ)) :
    ∫ y, f (angularInner x y) * Y y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * Y x) *
        ∫ t : J, f t * (legendre l).eval (t : ℝ) := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  let L : C(J, ℝ) →L[ℝ] ℝ :=
    (M.continuousMapIntegralCLM (Y.integrable μ.toSphere)).comp
      (ContinuousMap.compCLM ℝ ℝ (angularInner x))
  let R : C(J, ℝ) →L[ℝ] ℝ :=
    (μ.toSphere.real univ / 2 * Y x) •
      M.continuousMapIntegralCLM (μ := (volume : Measure J))
        ((legendre l).continuous.comp continuous_subtypeVal).integrable_of_compactSpace
  have hL (g : C(J, ℝ)) :
      L g = ∫ y, g (angularInner x y) * Y y ∂μ.toSphere := by
    simp [L, M, ContinuousMap.compCLM]
  have hR (g : C(J, ℝ)) :
      R g = (μ.toSphere.real univ / 2 * Y x) *
        ∫ t : J, g t * (legendre l).eval (t : ℝ) := by
    simp [R, M]
  rw [← hL, ← hR]
  apply DFunLike.congr_fun (ContinuousLinearMap.ext_on dense_span_range_legendre
    (Set.forall_mem_range.2 ?_) : L = R) f
  intro n
  rw [hL, hR]
  exact integral_legendre_eval_angularInner_mul_sphericalHarmonic μ n l hY x

/-- **Funk–Hecke on the two-sphere.** A continuous real zonal kernel acts on each
degree-`l` spherical harmonic by multiplication by half the sphere area times
`∫₋₁¹ f(t) P_l(t) dt`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_of_mem (l : ℕ) {Y : C(𝕊, ℝ)}
    (hY : ContinuousMap.toLp 2 μ.toSphere ℝ Y ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) {f : ℝ → ℝ} (hf : ContinuousOn f J) :
    ∫ y, f ⟪(x : V), (y : V)⟫_ℝ * Y y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * Y x) * ∫ t in J, f t * (legendre l).eval t := by
  rw [← integral_subtype measurableSet_Icc (fun t ↦ f t * (legendre l).eval t)]
  exact integral_comp_angularInner_mul_sphericalHarmonic μ l hY x
    ⟨f ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp hf⟩

/-- The Funk–Hecke formula for a basis spherical harmonic and a continuous real profile. -/
theorem integral_comp_inner_mul_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1)) (x : 𝕊)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) :
    ∫ y, f ⟪(x : V), (y : V)⟫_ℝ * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * sphericalHarmonic μ ⟨l, m⟩ x) *
        ∫ t in J, f t * (legendre l).eval t :=
  integral_comp_inner_mul_sphericalHarmonic_of_mem μ l
    (toLp_sphericalHarmonic_mem_sphericalHarmonicSubmodule μ l m) x hf

/-- The Funk–Hecke formula for a continuous complex zonal profile and a real degree-`l`
spherical harmonic. The eigenvalue is half the sphere area times `∫₋₁¹ f(t) P_l(t) dt`. -/
theorem integral_complex_comp_inner_mul_sphericalHarmonic_of_mem (l : ℕ) {Y : C(𝕊, ℝ)}
    (hY : ContinuousMap.toLp 2 μ.toSphere ℝ Y ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) {f : ℝ → ℂ} (hf : ContinuousOn f J) :
    ∫ y, f ⟪(x : V), (y : V)⟫_ℝ * (Y y : ℂ) ∂μ.toSphere =
      ((μ.toSphere.real univ / 2 * Y x : ℝ) : ℂ) *
        ∫ t in J, f t * Complex.ofReal ((legendre l).eval t) := by
  have hfJ : Continuous (f ∘ Subtype.val : J → ℂ) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hAng : Integrable (fun y : 𝕊 ↦ f ⟪(x : V), (y : V)⟫_ℝ * (Y y : ℂ)) μ.toSphere :=
    ((hfJ.comp (angularInner x).continuous).mul
      (Complex.continuous_ofReal.comp Y.continuous)).integrable_of_compactSpace
  have hP : IntegrableOn (fun t ↦ f t * Complex.ofReal ((legendre l).eval t)) J :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      (hf.mul (Complex.continuous_ofReal.comp (legendre l).continuous).continuousOn)
  apply Complex.ext
  · have hAr := integral_re hAng
    have hPr := integral_re hP
    simp only [RCLike.re_eq_complex_re] at hAr hPr
    rw [← hAr, Complex.re_ofReal_mul, ← hPr]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Function.comp_apply] using
      integral_comp_inner_mul_sphericalHarmonic_of_mem μ l hY x
        (Complex.continuous_re.comp_continuousOn hf)
  · have hAi := integral_im hAng
    have hPi := integral_im hP
    simp only [RCLike.im_eq_complex_im] at hAi hPi
    rw [← hAi, Complex.im_ofReal_mul, ← hPi]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Function.comp_apply] using
      integral_comp_inner_mul_sphericalHarmonic_of_mem μ l hY x
        (Complex.continuous_im.comp_continuousOn hf)

/-- The angular Fourier coefficient of a plane wave in degree `l` is the spherical
Bessel function of order `l`, times the sphere area, the phase `i^l` and the harmonic
evaluated in the wave's direction. -/
theorem integral_cexp_inner_mul_sphericalHarmonic_of_mem (l : ℕ) {Y : C(𝕊, ℝ)}
    (hY : ContinuousMap.toLp 2 μ.toSphere ℝ Y ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) (k : ℝ) :
    ∫ y, Complex.exp (Complex.I * k * (⟪(x : V), (y : V)⟫_ℝ : ℝ)) * (Y y : ℂ) ∂μ.toSphere =
      (μ.toSphere.real univ : ℂ) * Complex.I ^ l * sphericalBesselJ l k * (Y x : ℂ) := by
  have he : ContinuousOn (fun t : ℝ ↦ Complex.exp (Complex.I * k * t)) J := by fun_prop
  rw [integral_complex_comp_inner_mul_sphericalHarmonic_of_mem μ l hY x he]
  have hLeg : (∫ t in J, Complex.exp (Complex.I * k * t) * Complex.ofReal ((legendre l).eval t)) =
      2 * Complex.I ^ l * sphericalBesselJ l k := by
    simpa only [Complex.real_smul, mul_comm] using setIntegral_Icc_legendre_smul_cexp l k
  rw [hLeg]
  push_cast
  ring

/-- The plane-wave coefficient for a basis spherical harmonic. -/
theorem integral_cexp_inner_mul_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1))
    (x : 𝕊) (k : ℝ) :
    ∫ y, Complex.exp (Complex.I * k * (⟪(x : V), (y : V)⟫_ℝ : ℝ)) *
      (sphericalHarmonic μ ⟨l, m⟩ y : ℂ) ∂μ.toSphere =
      (μ.toSphere.real univ : ℂ) * Complex.I ^ l * sphericalBesselJ l k *
        (sphericalHarmonic μ ⟨l, m⟩ x : ℂ) :=
  integral_cexp_inner_mul_sphericalHarmonic_of_mem μ l
    (toLp_sphericalHarmonic_mem_sphericalHarmonicSubmodule μ l m) x k

end EpsilonEridani
