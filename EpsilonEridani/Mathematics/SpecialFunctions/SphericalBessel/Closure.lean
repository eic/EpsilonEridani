/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.PartialWave.Fourier
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Closure of the first-kind spherical Bessel functions

The partial-wave Fourier formula (Stein and Weiss, *Introduction to Fourier Analysis on
Euclidean Spaces*, Chapter IV, §3) uses `j_l(2πρr)` as the radial transform kernel in
Mathlib's frequency convention. The closure kernel combines two such Bessel factors,
with arguments `2πρr` and `2πρs` and normalization `(4π)²` from the angular integrations.
Changing variables to `k = 2πρ` gives the coefficient `2/π` with the frequency
measure `k² dk`, as in [NIST DLMF 1.17.14](https://dlmf.nist.gov/1.17.E14).

As the Gaussian damping is removed, integration against the kernel recovers the value of a
radially integrable profile at each positive radius where it is continuous. On compactly supported
test functions of any differentiability order on the positive half-line, the limit is evaluation
by the Dirac delta.

Gaussian-regularized Fourier inversion on a single partial wave combines
`fourier_eq_integral_sphericalBesselJ_of_sphericalHarmonic` with TauCeti's Gaussian damping
identity `TauCeti.fourierInv_fourier_mul_gaussian` and Mathlib's Gaussian approximate identity
`Real.tendsto_integral_gaussian_smul'`.
-/

public section

open Filter MeasureTheory Set
open scoped Distributions FourierTransform Topology

namespace EpsilonEridani

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : V) 1
local notation "R" => Ioi (0 : ℝ)
local notation "ν" => Measure.volumeIoiPow 2
local notation "A" => (((4 * Real.pi : ℝ) : ℂ))

private noncomputable def radialBesselIntegral (l : ℕ) (g : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ r : R, (sphericalBesselJ l (2 * Real.pi * ρ * r) : ℂ) * g r ∂ν

private theorem radialBesselIntegral_eq (l : ℕ) (g : ℝ → ℂ) (ρ : ℝ) :
    radialBesselIntegral l g ρ =
      ∫ r in R, (r : ℂ) ^ 2 * sphericalBesselJ l (2 * Real.pi * ρ * r) * g r := by
  rw [radialBesselIntegral, TauCeti.integral_volumeIoiPow 2
    (fun r ↦ (sphericalBesselJ l (2 * Real.pi * ρ * r) : ℂ) * g r)]
  simp only [Complex.real_smul, Complex.ofReal_pow, mul_assoc]

private noncomputable def radialGaussian (c ρ : ℝ) : ℂ :=
  Complex.exp ((-c⁻¹ * ρ ^ 2 : ℝ) : ℂ)

private theorem integrable_radialGaussian_comp_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : V ↦ radialGaussian c ‖w‖) := by
  simpa only [radialGaussian, Complex.ofReal_neg, neg_mul] using
    (TauCeti.integrable_cexp_neg_mul_sq_norm (inv_pos.mpr hc) :
      Integrable (fun w : V ↦ Complex.exp (-(c⁻¹ * ‖w‖ ^ 2 : ℝ))))

private theorem fourierInv_fourier_mul_gaussian_partialWave
    (l : ℕ) (m : Fin (2 * l + 1)) {f : V → ℂ} {g : ℝ → ℂ} (hf : Integrable f)
    (hmode : ∀ᵐ r ∂volume.restrict R, ∀ᵐ y : 𝕊 ∂(volume : Measure V).toSphere,
      f (r • (y : V)) = g r * (sphericalHarmonic volume ⟨l, m⟩ y : ℂ))
    {c : ℝ} (hc : 0 < c) (x : 𝕊) (s : ℝ) :
    𝓕⁻ (fun w : V ↦ 𝓕 f w * radialGaussian c ‖w‖) (s • (x : V)) =
      (sphericalHarmonic volume ⟨l, m⟩ x : ℂ) *
        (A ^ 2 * radialBesselIntegral l
          (fun ρ ↦ radialBesselIntegral l g ρ * radialGaussian c ρ) s) := by
  have hint := (integrable_radialGaussian_comp_norm hc).bdd_mul
    hf.continuous_fourier.aestronglyMeasurable
    (ae_of_all _ (Real.norm_fourier_le_integral_norm f))
  have hdampedMode :
      ∀ᵐ ρ ∂volume.restrict R, ∀ᵐ y : 𝕊 ∂(volume : Measure V).toSphere,
        𝓕 f (ρ • (y : V)) * radialGaussian c ‖ρ • (y : V)‖ =
          ((A * (-Complex.I) ^ l) *
            (radialBesselIntegral l g ρ * radialGaussian c ρ)) *
              (sphericalHarmonic volume ⟨l, m⟩ y : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact ae_of_all _ fun y ↦ by
      rw [fourier_eq_integral_sphericalBesselJ_of_sphericalHarmonic l m hf hmode,
        ← radialBesselIntegral_eq, norm_smul, norm_eq_of_mem_sphere y, mul_one,
        Real.norm_of_nonneg (le_of_lt hρ)]
      ring
  have hphase : (-Complex.I) ^ l * ((-1 : ℂ) ^ l * (-Complex.I) ^ l) = 1 := by
    rw [← mul_pow, ← mul_pow]
    simp
  calc
    _ = 𝓕 (fun w : V ↦ 𝓕 f w * radialGaussian c ‖w‖) ((-s) • (x : V)) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_smul]
    _ = (A * (-Complex.I) ^ l) * (sphericalHarmonic volume ⟨l, m⟩ x : ℂ) *
        radialBesselIntegral l (fun ρ ↦ (A * (-Complex.I) ^ l) *
          (radialBesselIntegral l g ρ * radialGaussian c ρ)) (-s) := by
      rw [fourier_eq_integral_sphericalBesselJ_of_sphericalHarmonic l m hint hdampedMode x (-s),
        radialBesselIntegral_eq]
    _ = _ := by
      rw [radialBesselIntegral, radialBesselIntegral]
      rw [← mul_assoc (sphericalHarmonic volume ⟨l, m⟩ x : ℂ), ← integral_const_mul,
        ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ρ ↦ by
        have harg : 2 * Real.pi * -s * (ρ : ℝ) = -(2 * Real.pi * s * ρ) := by ring
        have hparity :
            (sphericalBesselJ l (-(2 * Real.pi * s * ρ)) : ℂ) =
              (-1 : ℂ) ^ l * sphericalBesselJ l (2 * Real.pi * s * ρ) := by
          rw [sphericalBesselJ_neg]
          push_cast
          rfl
        dsimp only
        rw [harg, hparity]
        linear_combination
          ((A ^ 2 * (sphericalHarmonic volume ⟨l, m⟩ x : ℂ)) *
            (sphericalBesselJ l (2 * Real.pi * s * ρ) : ℂ) *
            radialBesselIntegral l g ρ * radialGaussian c ρ) * hphase

private theorem tendsto_radialBesselIntegral_gaussian (l : ℕ) {g : ℝ → ℂ}
    (hg : Integrable (fun r : R ↦ g r) ν) {s : ℝ} (hs : 0 < s) (hgs : ContinuousAt g s) :
    Tendsto (fun c : ℝ ↦ A ^ 2 * radialBesselIntegral l
      (fun ρ ↦ radialBesselIntegral l g ρ * radialGaussian c ρ) s) atTop (𝓝 (g s)) := by
  let m : Fin (2 * l + 1) := ⟨0, by omega⟩
  let Y : C(𝕊, ℝ) := sphericalHarmonic volume ⟨l, m⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝕊, Y x ≠ 0 := by
    simpa only [zero_apply] using
      DFunLike.ne_iff.mp (sphericalHarmonic_ne_zero volume ⟨l, m⟩)
  let Yℂ (y : 𝕊) : ℂ := Y y
  let f (v : V) := g ‖v‖ • TauCeti.sphereExtend Yℂ v
  have hYℂ : Continuous Yℂ := Complex.continuous_ofReal.comp Y.continuous
  have hf : Integrable f :=
    integrable_smul_sphereExtend (hYℂ.integrable_of_hasCompactSupport (.of_compactSpace _))
      (by simpa using hg)
  have hmode (r : ℝ) (hr : 0 < r) (y : 𝕊) :
      f (r • (y : V)) = g r * (Y y : ℂ) := by
    simp only [f, TauCeti.norm_smul_of_mem_sphere hr.le y,
      TauCeti.sphereExtend_smul_of_pos _ hr, TauCeti.sphereExtend_coe, smul_eq_mul, Yℂ]
  have hmodeAE : ∀ᵐ r ∂volume.restrict R, ∀ᵐ y : 𝕊 ∂(volume : Measure V).toSphere,
      f (r • (y : V)) = g r * (Y y : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ae_of_all _ (hmode r hr)
  have hn := TauCeti.norm_smul_of_mem_sphere hs.le x
  have hv : s • (x : V) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hs.ne')
  have hgn : ContinuousAt g ‖s • (x : V)‖ := hn.symm ▸ hgs
  have hcont : ContinuousAt f (s • (x : V)) :=
    (hgn.comp continuous_norm.continuousAt).smul
      (TauCeti.continuousAt_sphereExtend hv hYℂ.continuousAt)
  have ht := Real.tendsto_integral_gaussian_smul' hf hcont
  rw [hmode s hs x] at ht
  have ht' : Tendsto (fun c : ℝ ↦ (Y x : ℂ) * (A ^ 2 * radialBesselIntegral l
      (fun ρ ↦ radialBesselIntegral l g ρ * radialGaussian c ρ) s))
      atTop (𝓝 (g s * (Y x : ℂ))) := by
    apply ht.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    rw [← TauCeti.fourierInv_fourier_mul_gaussian hf hc,
      ← fourierInv_fourier_mul_gaussian_partialWave l m hf hmodeAE hc x s]
    simp only [radialGaussian]
  have hx' : (Y x : ℂ) ≠ 0 := by exact_mod_cast hx
  simpa only [← mul_assoc, inv_mul_cancel₀ hx', one_mul, mul_comm (g s) (Y x : ℂ)] using
    ht'.const_mul (Y x : ℂ)⁻¹

/-- The closure kernel of the degree-`l` spherical Bessel functions, normalized to act
on profiles integrated against `r² dr` on positive radii. For `c > 0`, the factor
`exp(-ρ²/c)` damps high frequencies, with the damping removed as `c → ∞`. -/
noncomputable def sphericalBesselClosureKernel (l : ℕ) (c s r : ℝ) : ℝ :=
  (4 * Real.pi) ^ 2 * ∫ ρ : R, sphericalBesselJ l (2 * Real.pi * s * ρ) *
    sphericalBesselJ l (2 * Real.pi * r * ρ) * Real.exp (-c⁻¹ * (ρ : ℝ) ^ 2) ∂ν

/-- The kernel integrates the product of the two Bessel factors over positive frequencies
against the squared frequency and the exponential factor `exp(-ρ²/c)`, which acts as a
Gaussian cutoff for `c > 0`. -/
theorem sphericalBesselClosureKernel_def (l : ℕ) (c s r : ℝ) :
    sphericalBesselClosureKernel l c s r =
      (4 * Real.pi) ^ 2 * ∫ ρ : R, sphericalBesselJ l (2 * Real.pi * s * ρ) *
        sphericalBesselJ l (2 * Real.pi * r * ρ) * Real.exp (-c⁻¹ * (ρ : ℝ) ^ 2) ∂ν := by
  rw [sphericalBesselClosureKernel]

/-- The spherical Bessel closure kernel is symmetric in its two radial arguments. -/
theorem sphericalBesselClosureKernel_comm (l : ℕ) (c s r : ℝ) :
    sphericalBesselClosureKernel l c s r = sphericalBesselClosureKernel l c r s := by
  unfold sphericalBesselClosureKernel
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ρ ↦ congrArg (· * Real.exp (-c⁻¹ * (ρ : ℝ) ^ 2)) (mul_comm _ _)

private theorem integrable_radialGaussian {c : ℝ} (hc : 0 < c) :
    Integrable (fun ρ : R ↦ radialGaussian c ρ) ν := by
  apply (integrable_volumeIoiPow_iff 2).mpr
  simpa using (integrable_fun_norm_addHaar (volume : Measure V)).mp
    (integrable_radialGaussian_comp_norm hc)

private theorem integral_sphericalBesselClosureKernel_mul (l : ℕ) {c : ℝ} (hc : 0 < c)
    (s : ℝ) {g : ℝ → ℂ} (hg : Integrable (fun r : R ↦ g r) ν) :
    (∫ r : R, (sphericalBesselClosureKernel l c s r : ℂ) * g r ∂ν) =
      A ^ 2 * radialBesselIntegral l
        (fun ρ ↦ radialBesselIntegral l g ρ * radialGaussian c ρ) s := by
  let B (r ρ : R) : ℂ := sphericalBesselJ l (2 * Real.pi * r * ρ)
  let Bs (ρ : R) : ℂ := sphericalBesselJ l (2 * Real.pi * s * ρ)
  have hB : Continuous (fun p : R × R ↦ Bs p.2 * B p.1 p.2) := by
    dsimp [Bs, B]
    fun_prop (discharger := exact continuous_sphericalBesselJ l)
  have hbound (p : R × R) : ‖Bs p.2 * B p.1 p.2‖ ≤ 1 := by
    rw [norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (by simpa [Bs] using abs_sphericalBesselJ_le_one l (2 * Real.pi * s * p.2))
      (by simpa [B] using abs_sphericalBesselJ_le_one l (2 * Real.pi * p.1 * p.2))
      (norm_nonneg _) zero_le_one
  have hint := (hg.mul_prod (integrable_radialGaussian hc)).bdd_mul
    hB.aestronglyMeasurable (ae_of_all _ hbound)
  calc
    _ = A ^ 2 * ∫ r : R, ∫ ρ : R, (Bs ρ * B r ρ) * (g r * radialGaussian c ρ) ∂ν ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r ↦ by
        dsimp only
        rw [sphericalBesselClosureKernel_def, Complex.ofReal_mul, Complex.ofReal_pow,
          ← integral_complex_ofReal, mul_assoc, ← integral_mul_const]
        congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun ρ ↦ by
          dsimp [B, Bs, radialGaussian]
          simp only [Complex.ofReal_mul, Complex.ofReal_exp]
          ring
    _ = _ := by
      rw [integral_integral_swap hint, radialBesselIntegral]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun ρ ↦ by
        dsimp only
        rw [radialBesselIntegral, ← integral_mul_const, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun r ↦ by
          have harg : 2 * Real.pi * (r : ℝ) * ρ = 2 * Real.pi * ρ * r := by ring
          dsimp [B, Bs]
          rw [harg]
          ring

/-- The regularized spherical Bessel closure kernel recovers any radially integrable
profile at each positive radius where the profile is continuous. -/
theorem tendsto_integral_sphericalBesselClosureKernel_mul (l : ℕ) {g : ℝ → ℂ}
    (hg : Integrable (fun r : R ↦ g r) ν) {s : ℝ} (hs : 0 < s) (hgs : ContinuousAt g s) :
    Tendsto (fun c : ℝ ↦ ∫ r : R, (sphericalBesselClosureKernel l c s r : ℂ) * g r ∂ν)
      atTop (𝓝 (g s)) := by
  apply (tendsto_radialBesselIntegral_gaussian l hg hs hgs).congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  exact (integral_sphericalBesselClosureKernel_mul l hc s hg).symm

/-- Spherical Bessel closure in the distributional sense on positive radii.
The normalized kernel, paired against `r² dr`, tends to the Dirac delta at `s` on
every `n`-times continuously differentiable compactly supported test function. -/
theorem tendsto_integral_sphericalBesselClosureKernel_mul_testFunction
    (l : ℕ) {s : ℝ} (hs : 0 < s) {n : ℕ∞} (φ : 𝓓^{n}(⟨R, isOpen_Ioi⟩, ℝ)) :
    Tendsto (fun c : ℝ ↦ ∫ r : R, sphericalBesselClosureKernel l c s r * φ r ∂ν)
      atTop (𝓝 (Distribution.delta s φ)) := by
  have hφ : Integrable (fun r : R ↦ φ r) ν :=
    (integrable_volumeIoiPow_iff 2).mpr
      (((continuous_pow 2).smul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.smul_left).integrableOn
  have ht := tendsto_integral_sphericalBesselClosureKernel_mul l hφ.ofReal hs
    (Complex.continuous_ofReal.comp φ.continuous).continuousAt
  simpa only [Function.comp_def, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re,
    Distribution.delta_apply] using Complex.continuous_re.continuousAt.tendsto.comp ht

end EpsilonEridani
