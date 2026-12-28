/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.Addition
public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.LegendreIntegral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.ContinuousMap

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
  ⟨fun y ↦ ⟨⟪(x : V), (y : V)⟫_ℝ, by
    have h := abs_real_inner_le_norm (x : V) (y : V)
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h
    exact abs_le.mp h⟩, (by fun_prop : Continuous fun y : 𝕊 ↦ ⟪(x : V), (y : V)⟫_ℝ).subtype_mk _⟩

attribute [local instance] Measure.Subtype.measureSpace

local instance : IsFiniteMeasure (volume : Measure J) :=
  ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact measure_Icc_lt_top⟩

/-- The Funk–Hecke identity for a single Legendre polynomial kernel. -/
private theorem integral_legendre_eval_angularInner_mul_sphericalHarmonic (n l : ℕ)
    (m : Fin (2 * l + 1)) (x : 𝕊) :
    ∫ y, (legendre n).eval (angularInner x y : ℝ) * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * sphericalHarmonic μ ⟨l, m⟩ x) *
        ∫ t : J, (legendre n).eval (t : ℝ) * (legendre l).eval (t : ℝ) := by
  calc
    _ = (μ.toSphere.real univ / (2 * n + 1)) *
        ∫ y, sphericalHarmonicKernel μ n x y * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have h := legendre_eval_inner_eq_sphereMeasure_div_mul_sphericalHarmonicKernel μ n x y
      simpa only [angularInner, ContinuousMap.coe_mk, mul_assoc] using
        congrArg (fun a : ℝ ↦ a * sphericalHarmonic μ ⟨l, m⟩ y) h
    _ = _ := by
      rw [integral_subtype measurableSet_Icc (fun t ↦
        (legendre n).eval t * (legendre l).eval t), setIntegral_Icc_legendre_mul_legendre]
      by_cases hnl : n = l
      · subst n
        simp
        ring
      · rw [integral_sphericalHarmonicKernel_mul_sphericalHarmonic_of_ne μ hnl]
        simp [hnl]

private theorem integral_comp_angularInner_mul_sphericalHarmonic (l : ℕ)
    (m : Fin (2 * l + 1)) (x : 𝕊) (f : C(J, ℝ)) :
    ∫ y, f (angularInner x y) * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * sphericalHarmonic μ ⟨l, m⟩ x) *
        ∫ t : J, f t * (legendre l).eval (t : ℝ) := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  let L : C(J, ℝ) →L[ℝ] ℝ :=
    (M.continuousMapIntegralCLM ((sphericalHarmonic μ ⟨l, m⟩).integrable μ.toSphere)).comp
      (ContinuousMap.compCLM ℝ ℝ (angularInner x))
  let R : C(J, ℝ) →L[ℝ] ℝ :=
    (μ.toSphere.real univ / 2 * sphericalHarmonic μ ⟨l, m⟩ x) •
      M.continuousMapIntegralCLM (μ := (volume : Measure J))
        ((legendre l).continuous.comp continuous_subtypeVal).integrable_of_compactSpace
  have hL (g : C(J, ℝ)) :
      L g = ∫ y, g (angularInner x y) * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere := by
    simp [L, M, ContinuousMap.compCLM]
  have hR (g : C(J, ℝ)) :
      R g = (μ.toSphere.real univ / 2 * sphericalHarmonic μ ⟨l, m⟩ x) *
        ∫ t : J, g t * (legendre l).eval (t : ℝ) := by
    simp [R, M]
  rw [← hL, ← hR]
  -- Both functionals are continuous, so equality on polynomials suffices.
  have hclosed : IsClosed {g : C(J, ℝ) | L g = R g} := isClosed_eq L.continuous R.continuous
  apply closure_minimal _ hclosed
    (show f ∈ closure (polynomialFunctions J : Set C(J, ℝ)) by
      rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
      simp)
  rw [polynomialFunctions_coe]
  rintro _ ⟨p, rfl⟩
  let A := (_root_.Polynomial.toContinuousMapOnAlgHom J).toLinearMap
  have hp : p ∈ Submodule.span ℝ (range legendreSequence) := by
    rw [legendreSequence.span (fun n ↦ isUnit_iff_ne_zero.mpr
      (_root_.Polynomial.leadingCoeff_ne_zero.mpr (legendreSequence.ne_zero n)))]
    trivial
  have h : p ∈ LinearMap.ker ((L.toLinearMap - R.toLinearMap).comp A) := by
    apply (Submodule.span_le.mpr ?_) hp
    rintro _ ⟨n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero]
    rw [hL, hR]
    simp only [A, AlgHom.toLinearMap_apply, legendreSequence_apply,
      _root_.Polynomial.toContinuousMapOnAlgHom_apply, _root_.Polynomial.toContinuousMapOn_apply,
      _root_.Polynomial.toContinuousMap_apply]
    exact integral_legendre_eval_angularInner_mul_sphericalHarmonic μ n l m x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp h)

/-- **Funk–Hecke on the two-sphere.** A continuous zonal kernel acts on each degree-`l`
spherical harmonic by the Legendre coefficient times half the area of the sphere. -/
theorem integral_comp_inner_mul_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1)) (x : 𝕊)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) :
    ∫ y, f ⟪(x : V), (y : V)⟫_ℝ * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      (μ.toSphere.real univ / 2 * sphericalHarmonic μ ⟨l, m⟩ x) *
        ∫ t in J, f t * (legendre l).eval t := by
  rw [← integral_subtype measurableSet_Icc (fun t ↦ f t * (legendre l).eval t)]
  exact integral_comp_angularInner_mul_sphericalHarmonic μ l m x
    ⟨f ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp hf⟩

/-- The angular Fourier coefficient of a plane wave in degree `l` is the spherical
Bessel function of order `l`, times the sphere area, the phase `i^l` and the harmonic
evaluated in the wave's direction. -/
theorem integral_cexp_inner_mul_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1))
    (x : 𝕊) (k : ℝ) :
    ∫ y, Complex.exp (Complex.I * k * (⟪(x : V), (y : V)⟫_ℝ : ℝ)) *
      (sphericalHarmonic μ ⟨l, m⟩ y : ℂ) ∂μ.toSphere =
      (μ.toSphere.real univ : ℂ) * Complex.I ^ l * sphericalBesselJ l k *
        (sphericalHarmonic μ ⟨l, m⟩ x : ℂ) := by
  let e (t : ℝ) := Complex.exp (Complex.I * k * t)
  let Y := sphericalHarmonic μ ⟨l, m⟩
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have hY : Integrable (fun y : 𝕊 ↦ e ⟪(x : V), (y : V)⟫_ℝ * (Y y : ℂ)) μ.toSphere :=
    ((he.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp Y.continuous)).integrable_of_compactSpace
  have hP : IntegrableOn (fun t ↦ e t * Complex.ofReal ((legendre l).eval t)) J :=
    (he.mul (Complex.continuous_ofReal.comp (legendre l).continuous)).integrableOn_Icc
  have hLeg : (∫ t in J, e t * Complex.ofReal ((legendre l).eval t)) =
      2 * Complex.I ^ l * sphericalBesselJ l k := by
    simpa only [Complex.real_smul, mul_comm, e] using setIntegral_Icc_legendre_smul_cexp l k
  have heq :
      ∫ y, e ⟪(x : V), (y : V)⟫_ℝ * (Y y : ℂ) ∂μ.toSphere =
        ((μ.toSphere.real univ / 2 * Y x : ℝ) : ℂ) *
          ∫ t in J, e t * Complex.ofReal ((legendre l).eval t) := by
    apply Complex.ext
    · have hYr := integral_re hY
      have hPr := integral_re hP
      simp only [RCLike.re_eq_complex_re] at hYr hPr
      rw [← hYr, Complex.re_ofReal_mul, ← hPr]
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Y,
        Function.comp_apply]
        using integral_comp_inner_mul_sphericalHarmonic μ l m x
          (Complex.continuous_re.comp he).continuousOn
    · have hYi := integral_im hY
      have hPi := integral_im hP
      simp only [RCLike.im_eq_complex_im] at hYi hPi
      rw [← hYi, Complex.im_ofReal_mul, ← hPi]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Y,
        Function.comp_apply]
        using integral_comp_inner_mul_sphericalHarmonic μ l m x
          (Complex.continuous_im.comp he).continuousOn
  rw [heq, hLeg]
  push_cast
  ring

end EpsilonEridani
