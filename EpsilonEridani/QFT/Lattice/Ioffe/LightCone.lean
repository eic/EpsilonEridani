/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.DensitySpace
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FirstMoment
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.Fourier.ZeroAtInfty
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Light-cone Ioffe-time distributions

With the invariant Ioffe time `ν = P·z`, the light-cone Ioffe-time distribution of a
collinear density `q` at a fixed scale is the integral of `exp(i ν x) q(x)` over momentum
fraction, using the light-cone phase convention of the quark quasi-distribution module.
The definition takes a real density on the full real line, so it
also applies to quark channels with a signed momentum fraction. The Mellin moment theorems below
assume that the density vanishes almost everywhere outside `[0, 1]`.

The transform is continuous and vanishes at large absolute Ioffe time for every density,
by totalization of the Fourier integral. For integrable densities it is injective up to
almost-everywhere equality, without assuming integrability of the transform itself. When both are
integrable, Fourier inversion with the negative physical phase recovers the density almost
everywhere. Differentiating the transform relates its derivatives
at the origin to the Mellin moments, with the factor `i^n` and the Mellin index `n+1`.

For a density on the momentum-fraction interval, taken in the Banach space
`DensitySpace 1 = L¹((0, 1], dx)`, the distribution at a fixed `ν` is the bounded functional
`lightConeIoffeTimeDistributionL ν`. It determines the density
(`DensitySpace.ext_lightConeIoffeTimeDistributionL`), is Lipschitz in `ν` with the norm of the
density as constant (`norm_lightConeIoffeTimeDistributionL_sub_le`), and is the sum of its expansion
in local operators, whose coefficients are the Mellin moments of the density
(`hasSum_lightConeIoffeTimeDistributionL`).

## References

* A. V. Radyushkin, *Quasi-parton distribution functions, momentum distributions, and
  pseudo-parton distribution functions*, Phys. Rev. D 96 (2017) 034025.
* K. Orginos, A. Radyushkin, J. Karpie and S. Zafeiropoulos,
  Phys. Rev. D 96 (2017) 094503.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Ioffe

open MeasureTheory Filter Set EpsilonEridani.QFT.Factorization.Convolution
open scoped FourierTransform ComplexConjugate Topology Nat
open Complex (I)

/-- The light-cone Ioffe-time distribution of a real density at fixed renormalization scale.
Mathlib uses a factor of `2π` in its Fourier phase, so the frequency is rescaled by
`-(2π)⁻¹` to obtain the positive physical phase. As with the Bochner integral, the transform
is totalized and vanishes identically for non-integrable densities. -/
def lightConeIoffeTimeDistribution (q : ℝ → ℝ) : ℝ → ℂ :=
  fun ν => 𝓕 (fun x : ℝ => (q x : ℂ)) ((-(2 * Real.pi))⁻¹ * ν)

/-- The light-cone distribution in Ioffe time as a rescaled Fourier integral. -/
theorem lightConeIoffeTimeDistribution_def (q : ℝ → ℝ) :
    lightConeIoffeTimeDistribution q =
      fun ν => 𝓕 (fun x : ℝ => (q x : ℂ)) ((-(2 * Real.pi))⁻¹ * ν) := (rfl)

/-- At Ioffe time `-(2π) w`, the distribution agrees with the Fourier transform at frequency `w`. -/
theorem lightConeIoffeTimeDistribution_neg_two_pi_mul (q : ℝ → ℝ) (w : ℝ) :
    lightConeIoffeTimeDistribution q (-(2 * Real.pi) * w) =
      𝓕 (fun x : ℝ => (q x : ℂ)) w := by
  have hp : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (by positivity)
  simp only [lightConeIoffeTimeDistribution_def, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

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

/-- The distribution at zero Ioffe time gives the totalized integral of the collinear density. -/
@[simp]
theorem lightConeIoffeTimeDistribution_apply_zero (q : ℝ → ℝ) :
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

/-- Negating the density negates its Ioffe-time distribution. -/
@[simp]
theorem lightConeIoffeTimeDistribution_neg (q : ℝ → ℝ) :
    lightConeIoffeTimeDistribution (-q) = -lightConeIoffeTimeDistribution q := by
  simpa only [neg_one_smul] using (lightConeIoffeTimeDistribution_smul (-1) q)

/-- The Ioffe-time distribution of a difference of integrable densities is the difference of
their distributions. -/
theorem lightConeIoffeTimeDistribution_sub (hq : Integrable q) (hr : Integrable r) :
    lightConeIoffeTimeDistribution (q - r) =
      lightConeIoffeTimeDistribution q - lightConeIoffeTimeDistribution r := by
  rw [sub_eq_add_neg, lightConeIoffeTimeDistribution_add hq hr.neg,
    lightConeIoffeTimeDistribution_neg, ← sub_eq_add_neg]

/-- The Ioffe-time amplitude is bounded by the totalized absolute integral of the density. -/
theorem norm_lightConeIoffeTimeDistribution_le (q : ℝ → ℝ) (ν : ℝ) :
    ‖lightConeIoffeTimeDistribution q ν‖ ≤ ∫ x, ‖q x‖ := by
  rw [lightConeIoffeTimeDistribution_def]
  simpa only [Complex.norm_real] using
    Real.norm_fourier_le_integral_norm (fun x : ℝ => (q x : ℂ)) ((-(2 * Real.pi))⁻¹ * ν)

/-- The Ioffe-time distribution of a density with integrable first moment `x ↦ |x| |q x|` is
Lipschitz in Ioffe time, with the integral of the first moment as constant. -/
theorem norm_lightConeIoffeTimeDistribution_sub_le (hq : Integrable fun x => ‖x‖ * ‖q x‖)
    (ν ν' : ℝ) :
    ‖lightConeIoffeTimeDistribution q ν - lightConeIoffeTimeDistribution q ν'‖ ≤
      |ν - ν'| * ∫ x, ‖x‖ * ‖q x‖ := by
  have h (ν : ℝ) : lightConeIoffeTimeDistribution q ν =
      𝓕⁻ (fun x : ℝ => (q x : ℂ)) ((2 * Real.pi)⁻¹ * ν) := by
    simp only [lightConeIoffeTimeDistribution_def, Real.fourierInv_eq_fourier_neg, inv_neg, neg_mul]
  have hF := Real.norm_fourierInv_sub_fourierInv_le (g := fun x : ℝ => (q x : ℂ))
    (by simpa only [Complex.norm_real] using hq) ((2 * Real.pi)⁻¹ * ν) ((2 * Real.pi)⁻¹ * ν')
  rw [h, h]
  refine hF.trans_eq ?_
  have hp : 0 < 2 * Real.pi := by positivity
  rw [← mul_sub, norm_mul, norm_inv, Real.norm_of_nonneg hp.le, mul_inv_cancel_left₀ hp.ne',
    Real.norm_eq_abs]
  simp only [Complex.norm_real]

/-- The totalized light-cone Ioffe-time distribution of every density is continuous. -/
@[fun_prop]
theorem continuous_lightConeIoffeTimeDistribution (q : ℝ → ℝ) :
    Continuous (lightConeIoffeTimeDistribution q) := by
  rw [lightConeIoffeTimeDistribution_def]
  exact (Real.uniformContinuous_fourier _).continuous.comp (continuous_const.mul continuous_id)

/-- The totalized Ioffe-time distribution decays in both directions of Ioffe time by the
Riemann–Lebesgue lemma. -/
theorem tendsto_lightConeIoffeTimeDistribution_cocompact (q : ℝ → ℝ) :
    Tendsto (lightConeIoffeTimeDistribution q) (cocompact ℝ) (𝓝 0) := by
  rw [lightConeIoffeTimeDistribution_def]
  exact (Real.zero_at_infty_fourier _).comp
    (Filter.tendsto_cocompact_mul_left₀ (inv_ne_zero (neg_ne_zero.mpr (by positivity))))

/-- Hermitian reflection in Ioffe time follows from the reality of the collinear density. -/
@[simp]
theorem lightConeIoffeTimeDistribution_apply_neg (q : ℝ → ℝ) (ν : ℝ) :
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
    simpa only [lightConeIoffeTimeDistribution_neg_two_pi_mul] using hw
  exact (hq.ofReal.ae_eq_of_fourier_eq hr.ofReal heq).mono fun _ hx =>
    Complex.ofReal_injective hx

/-- Integrability of the Ioffe-time distribution is equivalent to integrability of the Fourier
transform of the complex-valued density, since their arguments differ by a nonzero rescaling. -/
theorem integrable_lightConeIoffeTimeDistribution_iff (q : ℝ → ℝ) :
    Integrable (lightConeIoffeTimeDistribution q) ↔
      Integrable (𝓕 (fun x : ℝ => (q x : ℂ))) := by
  rw [lightConeIoffeTimeDistribution_def]
  exact integrable_comp_mul_left_iff _ (inv_ne_zero (neg_ne_zero.mpr (by positivity)))

/-- The Fourier transform of the Ioffe-time distribution at the physically rescaled frequency
`x/(2π)` is `2π` times the inverse Fourier transform of the density's Fourier transform at `x`.
This identity holds for the totalized Fourier integrals. -/
theorem fourier_lightConeIoffeTimeDistribution (q : ℝ → ℝ) (x : ℝ) :
    𝓕 (lightConeIoffeTimeDistribution q) ((2 * Real.pi)⁻¹ * x) =
      (2 * Real.pi) • 𝓕⁻ (𝓕 (fun x : ℝ => (q x : ℂ))) x := by
  -- The change-of-variables lemma uses scalar multiplication for the frequency rescaling.
  simp only [lightConeIoffeTimeDistribution_def, ← smul_eq_mul ((-(2 * Real.pi))⁻¹)]
  rw [TauCeti.fourier_comp_smul]
  have hJacobian : |(-(2 * Real.pi))⁻¹ ^ Module.finrank ℝ ℝ|⁻¹ = 2 * Real.pi := by
    simp
  have hfreq : ((-(2 * Real.pi))⁻¹)⁻¹ • ((2 * Real.pi)⁻¹ * x) = -x := by
    simp only [inv_inv, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  rw [hJacobian, hfreq, Real.fourierInv_eq_fourier_neg]

/-- Inversion in physical Ioffe time carries the Jacobian `1/(2π)`. If both the density
and its Ioffe-time distribution are integrable, the inversion holds almost everywhere. -/
theorem fourier_lightConeIoffeTimeDistribution_ae_eq (hq : Integrable q)
    (hM : Integrable (lightConeIoffeTimeDistribution q)) :
    (fun x => (2 * Real.pi)⁻¹ • 𝓕 (lightConeIoffeTimeDistribution q)
      ((2 * Real.pi)⁻¹ * x)) =ᵐ[volume] fun x => (q x : ℂ) := by
  have hp : 0 < 2 * Real.pi := by positivity
  filter_upwards [hq.ofReal.fourierInv_fourier_ae_eq
    ((integrable_lightConeIoffeTimeDistribution_iff q).mp hM)] with x hx
  rw [fourier_lightConeIoffeTimeDistribution, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, hx]

/-- Integrable momentum-weighted densities through order `n` give an Ioffe-time distribution
that is `C^n`. -/
theorem contDiff_lightConeIoffeTimeDistribution {n : ℕ∞}
    (hq : ∀ k : ℕ, k ≤ n → Integrable (fun x => x ^ k * q x)) :
    ContDiff ℝ n (lightConeIoffeTimeDistribution q) := by
  rw [lightConeIoffeTimeDistribution_def]
  refine (Real.contDiff_fourier (f := fun x : ℝ => (q x : ℂ)) (N := n) fun k hk => ?_).comp
    (contDiff_const.mul contDiff_id)
  simpa [norm_mul, norm_pow] using (hq k hk).norm

/-- The `n`-th Ioffe-time derivative is `i^n` times the distribution of the density weighted
by `x^n`, provided the weighted densities through order `n` are integrable. -/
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
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
    ring
  have hscalar : (↑((-(2 * Real.pi))⁻¹) : ℂ) * (-2 * (Real.pi : ℂ) * I) = I := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq, Real.fourier_const_smul, lightConeIoffeTimeDistribution_def]
  funext ν
  simp only [Pi.smul_apply, ← Complex.coe_smul, Complex.ofReal_pow, smul_smul]
  congr 1
  simpa only [mul_pow] using congrArg (fun z : ℂ => z ^ n) hscalar

/-- For a collinear density integrable on and supported almost everywhere on the unit interval,
the derivatives at zero Ioffe time recover its Mellin moments. The derivative of order
`n` corresponds to Mellin index `n+1`. -/
theorem iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinDis (n : ℕ)
    (hq : IntegrableOn q (Icc 0 1)) (hs : ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 → q x = 0) :
    iteratedDeriv n (lightConeIoffeTimeDistribution q) 0 =
      I ^ n * mellinDis q ((n : ℂ) + 1) := by
  have hzero (k : ℕ) : ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 → x ^ k * q x = 0 :=
    hs.mono fun x hx hx' => by simp [hx hx']
  rw [iteratedDeriv_lightConeIoffeTimeDistribution n
    (fun k _ => (integrableOn_Icc_pow_mul hq k).integrable_of_ae_notMem_eq_zero (hzero k)),
    Pi.smul_apply, smul_eq_mul, lightConeIoffeTimeDistribution_apply_zero,
    mellinDis_natCast_add_one_eq_ofReal, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hzero n)]

/-- For a collinear PDF integrable on and supported almost everywhere on the unit interval,
the Ioffe-time derivative of order `n` at zero gives the `n`-th moment at the chosen parton
index and scale, with the factor `i^n`. -/
theorem iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinMoment
    {Flavor : Type} (f : Particles.Parton.PDF.Pdf Flavor) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : IntegrableOn (fun x => f i x Q2) (Icc 0 1))
    (hs : ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 → f i x Q2 = 0) :
    iteratedDeriv n (lightConeIoffeTimeDistribution (fun x => f i x Q2)) 0 =
      I ^ n * (Particles.Parton.PDF.mellinMoment f n i Q2 : ℂ) := by
  rw [iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinDis n hf hs,
    mellinDis_eq_mellinMoment]

/-! ### The Ioffe-time distribution as a bounded functional -/

/-- The light-cone Ioffe-time distribution `∫₀¹ exp (i ν x) f x dx` at the Ioffe time `ν`, as a
bounded real-linear functional of the density `f` on `(0, 1]`. -/
def lightConeIoffeTimeDistributionL (ν : ℝ) : DensitySpace 1 →L[ℝ] ℂ :=
  ((ZeroAtInftyContinuousMap.evalCLM ℂ ((-(2 * Real.pi))⁻¹ * ν)).comp
      (TauCeti.fourierL1ToC0 ℝ ℂ)).restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 1 volume ∘L
      ((TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioc.nullMeasurableSet).comp
        (TauCeti.castLpₗᵢ momentMeasure_one).toLinearIsometry).toContinuousLinearMap

/-- The functional `lightConeIoffeTimeDistributionL ν` is the Ioffe-time distribution of the
representative `⇑f`, extended by zero outside `(0, 1]`. For an arbitrary convergent density see
`lightConeIoffeTimeDistributionL_toDensitySpace`. -/
theorem lightConeIoffeTimeDistributionL_apply (ν : ℝ) (f : DensitySpace 1) :
    lightConeIoffeTimeDistributionL ν f =
      lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν := by
  let g : Lp ℝ 1 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) momentMeasure_one f
  have hg : ⇑g = f := funext (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) momentMeasure_one f)
  rw [lightConeIoffeTimeDistribution_def, ← hg]
  simp only [lightConeIoffeTimeDistributionL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ZeroAtInftyContinuousMap.evalCLM_apply,
    TauCeti.fourierL1ToC0_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_comp,
    Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
  refine Real.fourier_congr_ae ((Complex.ofRealCLM.coeFn_compLpL (p := 1) _).trans ?_) _
  filter_upwards [TauCeti.coeFn_extendByZeroRestrict ℝ measurableSet_Ioc.nullMeasurableSet g]
    with x hx
  rw [Complex.ofRealCLM_apply, hx]

/-- The functional `lightConeIoffeTimeDistributionL ν` on the class of `f` is the Ioffe-time
distribution of `f`, restricted to `(0, 1]`. -/
@[simp]
theorem lightConeIoffeTimeDistributionL_toDensitySpace (ν : ℝ) {f : ℝ → ℝ}
    (hf : MellinDisConvergent f (1 : ℝ)) :
    lightConeIoffeTimeDistributionL ν hf.toDensitySpace =
      lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν := by
  rw [lightConeIoffeTimeDistributionL_apply,
    lightConeIoffeTimeDistribution_congr_ae
      ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 hf.coeFn_toDensitySpace)]

/-- The functional `lightConeIoffeTimeDistributionL ν` has norm at most `1`. -/
theorem norm_lightConeIoffeTimeDistributionL_le (ν : ℝ) : ‖lightConeIoffeTimeDistributionL ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [lightConeIoffeTimeDistributionL_apply, one_mul]
    refine (norm_lightConeIoffeTimeDistribution_le _ ν).trans_eq ?_
    simp only [norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioc,
      f.norm_eq_integral_norm]

/-- The physical Fourier integral over the momentum-fraction interval. -/
theorem lightConeIoffeTimeDistributionL_eq_integral (ν : ℝ) (f : DensitySpace 1) :
    lightConeIoffeTimeDistributionL ν f =
      ∫ x in Ioc (0 : ℝ) 1, Complex.exp (↑(ν * x) * I) * (f x : ℂ) := by
  rw [lightConeIoffeTimeDistributionL_apply, lightConeIoffeTimeDistribution_eq_integral,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]

/-- At zero Ioffe time the distribution is the first Mellin moment `∫₀¹ f x dx` of the density,
for a quark density the quark number. -/
@[simp]
theorem lightConeIoffeTimeDistributionL_zero_apply (f : DensitySpace 1) :
    lightConeIoffeTimeDistributionL 0 f = mellinDisL (N := 1) (by simp) f := by
  simp [lightConeIoffeTimeDistributionL_eq_integral, mellinDisL_apply, mellinDis_def]

/-- The Ioffe-time distribution of a density is continuous in Ioffe time. -/
@[fun_prop]
theorem continuous_lightConeIoffeTimeDistributionL_apply (f : DensitySpace 1) :
    Continuous fun ν => lightConeIoffeTimeDistributionL ν f := by
  simp only [lightConeIoffeTimeDistributionL_apply]
  fun_prop

/-- The Ioffe-time distribution of a density on `(0, 1]` is Lipschitz in Ioffe time, with the
norm of the density as constant, since `|x| ≤ 1` there. -/
theorem norm_lightConeIoffeTimeDistributionL_sub_le (ν ν' : ℝ) (f : DensitySpace 1) :
    ‖lightConeIoffeTimeDistributionL ν f - lightConeIoffeTimeDistributionL ν' f‖ ≤
      |ν - ν'| * ‖f‖ := by
  have hf := (f.integrable_indicator_coeFn le_rfl).norm
  have hle (x : ℝ) : ‖x‖ * ‖(Ioc 0 1).indicator f x‖ ≤ ‖(Ioc 0 1).indicator f x‖ := by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [abs_of_pos hx.1] using hx.2)
    · simp [hx]
  have hq : Integrable fun x => ‖x‖ * ‖(Ioc 0 1).indicator f x‖ :=
    hf.mono' (continuous_norm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by simpa using hle x)
  rw [lightConeIoffeTimeDistributionL_apply, lightConeIoffeTimeDistributionL_apply]
  refine (norm_lightConeIoffeTimeDistribution_sub_le hq ν ν').trans
    (mul_le_mul_of_nonneg_left ((integral_mono hq hf hle).trans_eq ?_) (abs_nonneg _))
  simp only [f.norm_eq_integral_norm, norm_indicator_eq_indicator_norm,
    integral_indicator measurableSet_Ioc]

/-- The bound `norm_lightConeIoffeTimeDistributionL_sub_le` as a Lipschitz condition. -/
theorem lipschitzWith_lightConeIoffeTimeDistributionL_apply (f : DensitySpace 1) :
    LipschitzWith ‖f‖₊ fun ν => lightConeIoffeTimeDistributionL ν f :=
  LipschitzWith.of_dist_le_mul fun ν ν' => by
    rw [dist_eq_norm, Real.dist_eq, coe_nnNorm, mul_comm]
    exact norm_lightConeIoffeTimeDistributionL_sub_le ν ν' f

/-- **The expansion in local operators.** The Ioffe-time distribution is the sum of its Taylor
series at `ν = 0`, `Q ν = ∑ₙ (i ν) ^ n / n! M[f](n + 1)`, whose coefficients are the Mellin moments
of the density. -/
theorem hasSum_lightConeIoffeTimeDistributionL (ν : ℝ) (f : DensitySpace 1) :
    HasSum (fun n : ℕ => (ν * I) ^ n / n ! * mellinDisL (N := n + 1) (by simp) f)
      (lightConeIoffeTimeDistributionL ν f) := by
  have hb (n : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
      ‖(↑(ν * x) * I) ^ n / (n ! : ℂ)‖ ≤ |ν| ^ n / n ! := by
    have hx0 := hx.1
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hx.1]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  have hint (n : ℕ) : IntegrableOn (fun x : ℝ => (↑(ν * x) * I) ^ n / n ! * (f x : ℂ))
      (Ioc 0 1) :=
    (f.integrableOn_coeFn le_rfl).ofReal.bdd_mul (c := |ν| ^ n / n !) (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => hb n hx)
  have hsum : Summable fun n : ℕ =>
      ∫ x in Ioc (0 : ℝ) 1, ‖(↑(ν * x) * I) ^ n / n ! * (f x : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial |ν|).mul_right ‖f‖)
    rw [f.norm_eq_integral_norm, ← integral_const_mul]
    refine setIntegral_mono_on (hint n).norm ((f.integrableOn_coeFn le_rfl).norm.const_mul _)
      measurableSet_Ioc fun x hx => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb n hx) (norm_nonneg _)
  convert hasSum_integral_of_summable_integral_norm hint hsum using 1
  · funext n
    rw [mellinDisL_apply, mellinDis_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    ring
  · rw [lightConeIoffeTimeDistributionL_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [tsum_mul_right]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

end EpsilonEridani.QFT.Lattice.Ioffe

namespace EpsilonEridani.QFT.Factorization.Convolution

open MeasureTheory Set Lattice.Ioffe

/-- An element of `DensitySpace 1` is determined by its Ioffe-time distribution. -/
theorem DensitySpace.ext_lightConeIoffeTimeDistributionL {f g : DensitySpace 1}
    (h : ∀ ν, lightConeIoffeTimeDistributionL ν f = lightConeIoffeTimeDistributionL ν g) :
    f = g := by
  have hfg := (lightConeIoffeTimeDistribution_eq_iff (f.integrable_indicator_coeFn le_rfl)
    (g.integrable_indicator_coeFn le_rfl)).1
      (funext fun ν => by simpa only [lightConeIoffeTimeDistributionL_apply] using h ν)
  exact Lp.ext (ae_momentMeasure 1 ▸ (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).2 hfg)

end EpsilonEridani.QFT.Factorization.Convolution
