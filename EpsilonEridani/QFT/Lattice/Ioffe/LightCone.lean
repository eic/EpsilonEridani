/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Mellin
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.Fourier.ZeroAtInfty
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Light-cone Ioffe-time distributions

With the invariant Ioffe time `ν = P·z`, the light-cone Ioffe-time distribution of a
collinear density `q` at a fixed scale is the integral of `exp(i ν x) q(x)` over momentum
fraction, using the light-cone phase convention of the quark quasi-distribution module.
The definition takes a real density on the full real line, so it
also applies to quark channels with a signed momentum fraction. For the individual collinear
PDFs the support is `[0, 1]`.

For integrable densities the transform is continuous, vanishes at large absolute Ioffe time,
and is injective up to almost-everywhere equality, without assuming integrability
of the transform itself. When both are integrable, Fourier inversion with the negative physical
phase recovers the density almost everywhere. Differentiating the transform relates its derivatives
at the origin to the Mellin moments, with the factor `i^n` and the Mellin index `n+1`.

## References

* A. V. Radyushkin, *Quasi-parton distribution functions, momentum distributions, and
  pseudo-parton distribution functions*, Phys. Rev. D 96 (2017) 034025.
* K. Orginos, A. Radyushkin, J. Karpie and S. Zafeiropoulos,
  Phys. Rev. D 96 (2017) 094503.

Fourier uniqueness and almost-everywhere inversion use TauCeti's
`MeasureTheory.Integrable.ae_eq_of_fourier_eq` and `fourierInv_fourier_ae_eq`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Ioffe

open MeasureTheory Filter Set EpsilonEridani.QFT.Factorization.Convolution
open scoped FourierTransform ComplexConjugate Topology
open Complex (I)

/-- The light-cone Ioffe-time distribution of a real density at fixed renormalization scale.
Mathlib uses a factor of `2π` in its Fourier phase, so the frequency is rescaled by
`-(2π)⁻¹` to obtain the positive physical phase. As with the Bochner integral, the transform
is totalized; its physical analytic properties are stated for integrable densities. -/
def lightConeIoffeTimeDistribution (q : ℝ → ℝ) : ℝ → ℂ :=
  fun ν => 𝓕 (fun x : ℝ => (q x : ℂ)) ((-(2 * Real.pi))⁻¹ * ν)

/-- The light-cone distribution in Ioffe time as a rescaled Fourier integral. -/
theorem lightConeIoffeTimeDistribution_def (q : ℝ → ℝ) :
    lightConeIoffeTimeDistribution q =
      fun ν => 𝓕 (fun x : ℝ => (q x : ℂ)) ((-(2 * Real.pi))⁻¹ * ν) := (rfl)

/-- The physical Fourier phase with Ioffe time `ν = P·z`. -/
theorem lightConeIoffeTimeDistribution_eq_integral (q : ℝ → ℝ) (ν : ℝ) :
    lightConeIoffeTimeDistribution q ν =
      ∫ x : ℝ, Complex.exp (↑(ν * x) * I) * (q x : ℂ) := by
  simp only [lightConeIoffeTimeDistribution_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h : -2 * Real.pi * x * ((-(2 * Real.pi))⁻¹ * ν) = ν * x := by
    field_simp [Real.pi_ne_zero]
  simp only [h, smul_eq_mul]

variable {q r : ℝ → ℝ}

/-- The distribution at zero Ioffe time counts the integral of an integrable collinear density. -/
@[simp]
theorem lightConeIoffeTimeDistribution_apply_zero (_hq : Integrable q) :
    lightConeIoffeTimeDistribution q 0 = (∫ x, q x : ℝ) := by
  simp only [lightConeIoffeTimeDistribution_def, mul_zero, Real.fourier_apply_zero]
  exact integral_ofReal

/-- Addition of integrable densities adds their Ioffe-time distributions. -/
theorem lightConeIoffeTimeDistribution_add (hq : Integrable q) (hr : Integrable r) :
    lightConeIoffeTimeDistribution (q + r) =
      lightConeIoffeTimeDistribution q + lightConeIoffeTimeDistribution r := by
  have hqC : Integrable (fun x : ℝ => (q x : ℂ)) := hq.ofReal
  have hrC : Integrable (fun x : ℝ => (r x : ℂ)) := hr.ofReal
  funext ν
  simp only [lightConeIoffeTimeDistribution_def, Pi.add_apply, Complex.ofReal_add]
  exact congrFun (hqC.fourier_add hrC) ((-(2 * Real.pi))⁻¹ * ν)

/-- Rescaling a density rescales its Ioffe-time distribution. -/
@[simp]
theorem lightConeIoffeTimeDistribution_smul (c : ℝ) (q : ℝ → ℝ) :
    lightConeIoffeTimeDistribution (c • q) = c • lightConeIoffeTimeDistribution q := by
  have hc : (fun x : ℝ => (↑((c • q) x) : ℂ)) =
      (c : ℂ) • (fun x : ℝ => (q x : ℂ)) := by
    funext x
    simp [smul_eq_mul]
  rw [lightConeIoffeTimeDistribution_def, hc, Real.fourier_const_smul,
    lightConeIoffeTimeDistribution_def]
  funext ν
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- The zero density has zero Ioffe-time distribution. -/
@[simp]
theorem lightConeIoffeTimeDistribution_zero :
    lightConeIoffeTimeDistribution 0 = 0 := by
  simpa only [zero_smul] using (lightConeIoffeTimeDistribution_smul 0 (0 : ℝ → ℝ))

/-- The Ioffe-time amplitude of an integrable density is bounded by its absolute integral. -/
theorem norm_lightConeIoffeTimeDistribution_le (_hq : Integrable q) (ν : ℝ) :
    ‖lightConeIoffeTimeDistribution q ν‖ ≤ ∫ x, ‖q x‖ := by
  rw [lightConeIoffeTimeDistribution_def]
  simpa only [Complex.norm_real] using
    Real.norm_fourier_le_integral_norm (fun x : ℝ => (q x : ℂ)) ((-(2 * Real.pi))⁻¹ * ν)

/-- The light-cone Ioffe-time distribution of an integrable density is continuous. -/
theorem continuous_lightConeIoffeTimeDistribution (_hq : Integrable q) :
    Continuous (lightConeIoffeTimeDistribution q) := by
  rw [lightConeIoffeTimeDistribution_def]
  exact (Real.uniformContinuous_fourier _).continuous.comp (continuous_const.mul continuous_id)

/-- For an integrable density, the Riemann–Lebesgue lemma gives decay in both directions of
Ioffe time. -/
theorem tendsto_lightConeIoffeTimeDistribution_cocompact (_hq : Integrable q) :
    Tendsto (lightConeIoffeTimeDistribution q) (cocompact ℝ) (𝓝 0) := by
  rw [lightConeIoffeTimeDistribution_def]
  exact (Real.zero_at_infty_fourier _).comp
    (Filter.tendsto_cocompact_mul_left₀ (inv_ne_zero (neg_ne_zero.mpr (by positivity))))

/-- Hermitian reflection in Ioffe time follows from the reality of the collinear density. -/
theorem lightConeIoffeTimeDistribution_neg (q : ℝ → ℝ) (ν : ℝ) :
    lightConeIoffeTimeDistribution q (-ν) = conj (lightConeIoffeTimeDistribution q ν) := by
  simp only [lightConeIoffeTimeDistribution_def, mul_neg]
  have hstar : star (fun x : ℝ => (q x : ℂ)) = (fun x : ℝ => (q x : ℂ)) := by
    funext x
    simp
  simpa only [hstar, neg_neg] using
    Real.fourier_star_apply (fun x : ℝ => (q x : ℂ)) (-((-(2 * Real.pi))⁻¹ * ν))

/-- The Ioffe-time distribution is unchanged by changes on a Lebesgue null set. -/
theorem lightConeIoffeTimeDistribution_congr_ae (h : q =ᵐ[volume] r) :
    lightConeIoffeTimeDistribution q = lightConeIoffeTimeDistribution r := by
  funext ν
  rw [lightConeIoffeTimeDistribution_def, lightConeIoffeTimeDistribution_def]
  exact Real.fourier_congr_ae (h.mono fun x hx => congrArg Complex.ofReal hx) _

/-- All Ioffe times determine an integrable density almost everywhere. Integrability of the
Ioffe-time distribution is not required for this uniqueness theorem. -/
theorem lightConeIoffeTimeDistribution_eq_iff (hq : Integrable q) (hr : Integrable r) :
    lightConeIoffeTimeDistribution q = lightConeIoffeTimeDistribution r ↔ q =ᵐ[volume] r := by
  refine ⟨fun h => ?_, lightConeIoffeTimeDistribution_congr_ae⟩
  have heq : 𝓕 (fun x : ℝ => (q x : ℂ)) = 𝓕 (fun x : ℝ => (r x : ℂ)) := by
    funext w
    have hw := congrFun h (-(2 * Real.pi) * w)
    simpa [lightConeIoffeTimeDistribution_def, ← mul_assoc, Real.pi_ne_zero] using hw
  exact (hq.ofReal.ae_eq_of_fourier_eq hr.ofReal heq).mono fun _ hx =>
    Complex.ofReal_injective hx

/-- Inversion in physical Ioffe time carries the Jacobian `1/(2π)`. If both the density
and its Ioffe-time distribution are integrable, the inversion holds almost everywhere. -/
theorem fourier_lightConeIoffeTimeDistribution_ae_eq (hq : Integrable q)
    (hM : Integrable (lightConeIoffeTimeDistribution q)) :
    (fun x => (2 * Real.pi)⁻¹ • 𝓕 (lightConeIoffeTimeDistribution q)
      ((2 * Real.pi)⁻¹ * x)) =ᵐ[volume] fun x => (q x : ℂ) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hF : Integrable (𝓕 (fun x : ℝ => (q x : ℂ))) :=
    (integrable_comp_mul_left_iff _ (inv_ne_zero (neg_ne_zero.mpr hp.ne'))).mp
      (by simpa only [lightConeIoffeTimeDistribution_def] using hM)
  filter_upwards [hq.ofReal.fourierInv_fourier_ae_eq hF] with x hx
  have hscale : 𝓕 (lightConeIoffeTimeDistribution q) ((2 * Real.pi)⁻¹ * x) =
      (2 * Real.pi) • 𝓕⁻ (𝓕 (fun x : ℝ => (q x : ℂ))) x := by
    simpa [lightConeIoffeTimeDistribution_def, Module.finrank_self, abs_of_pos hp,
      hp.ne', smul_eq_mul, ← mul_assoc, Real.fourierInv_eq_fourier_neg] using
      TauCeti.fourier_comp_smul (𝓕 (fun x : ℝ => (q x : ℂ))) (-(2 * Real.pi))⁻¹
        ((2 * Real.pi)⁻¹ * x)
  rw [hscale, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, hx]

/-- Integrable momentum-weighted densities through order `n` give an Ioffe-time distribution
that is `C^n`. -/
theorem contDiff_lightConeIoffeTimeDistribution {n : ℕ∞}
    (hq : ∀ k : ℕ, k ≤ n → Integrable (fun x => x ^ k * q x)) :
    ContDiff ℝ n (lightConeIoffeTimeDistribution q) := by
  rw [lightConeIoffeTimeDistribution_def]
  refine (Real.contDiff_fourier (f := fun x : ℝ => (q x : ℂ)) (N := n) fun k hk => ?_).comp
    (contDiff_const.mul contDiff_id)
  simpa only [Complex.norm_real, ← norm_pow, ← norm_mul] using (hq k hk).norm

/-- Differentiation in Ioffe time multiplies the density by the corresponding power of
the momentum fraction. The hypotheses justify each differentiation under the Fourier integral. -/
theorem iteratedDeriv_lightConeIoffeTimeDistribution (n : ℕ)
    (hq : ∀ k ≤ n, Integrable (fun x => x ^ k * q x)) :
    iteratedDeriv n (lightConeIoffeTimeDistribution q) =
      I ^ n • lightConeIoffeTimeDistribution (fun x => x ^ n * q x) := by
  have hqC (k : ℕ) (hk : k ≤ (n : ℕ∞)) :
      Integrable (fun x : ℝ => x ^ k • (q x : ℂ)) := by
    have hkC : Integrable (fun x : ℝ => (↑(x ^ k * q x) : ℂ)) :=
      (hq k (by exact_mod_cast hk)).ofReal
    simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow] using hkC
  rw [lightConeIoffeTimeDistribution_def, TauCeti.iteratedDeriv_comp_mul_left,
    Real.iteratedDeriv_fourier hqC (le_refl (n : ℕ∞))]
  have heq : (fun x : ℝ => (-2 * (Real.pi : ℂ) * I * x) ^ n • (q x : ℂ)) =
      (-2 * (Real.pi : ℂ) * I) ^ n • (fun x : ℝ => (↑(x ^ n * q x) : ℂ)) := by
    funext x
    simp [smul_eq_mul]
    ring
  rw [heq, Real.fourier_const_smul, lightConeIoffeTimeDistribution_def]
  funext ν
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  push_cast
  rw [← mul_pow]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- For an integrable collinear density supported almost everywhere on the unit interval,
the derivatives at zero Ioffe time recover its Mellin moments. The derivative of order
`n` corresponds to Mellin index `n+1`. -/
theorem iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinDis (n : ℕ)
    (hq : Integrable q) (hs : ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 → q x = 0) :
    iteratedDeriv n (lightConeIoffeTimeDistribution q) 0 =
      I ^ n * mellinDis q ((n : ℂ) + 1) := by
  have hmom (k : ℕ) (_ : k ≤ n) : Integrable (fun x => x ^ k * q x) := by
    refine hq.norm.mono' ((continuous_pow k).aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
    filter_upwards [hs] with x hx
    by_cases h : x ∈ Icc (0 : ℝ) 1
    · rw [norm_mul, norm_pow, Real.norm_eq_abs x]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [h.1], h.2⟩))
    · simp [hx h]
  rw [iteratedDeriv_lightConeIoffeTimeDistribution n hmom, Pi.smul_apply, smul_eq_mul,
    lightConeIoffeTimeDistribution_apply_zero (hmom n le_rfl),
    mellinDis_natCast_add_one_eq_ofReal, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hs.mono fun x hx hx' => by simp [hx hx'])]

/-- In the collinear PDF vocabulary, the Ioffe-time derivative of order `n` gives the
`n`-th moment at the chosen parton index and scale, with the factor `i^n`. -/
theorem iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinMoment
    {Flavor : Type} (f : Particles.Parton.PDF.Pdf Flavor) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : Integrable (fun x => f i x Q2))
    (hs : ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 → f i x Q2 = 0) :
    iteratedDeriv n (lightConeIoffeTimeDistribution (fun x => f i x Q2)) 0 =
      I ^ n * (Particles.Parton.PDF.mellinMoment f n i Q2 : ℂ) := by
  rw [iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinDis n hf hs,
    mellinDis_eq_mellinMoment]

end EpsilonEridani.QFT.Lattice.Ioffe
