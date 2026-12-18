/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.ImpactParameter
import EpsilonEridani.Mathematics.MeasureTheory.Integral.AsymptoticsExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# The transverse radius of a GPD as a function of the momentum fraction

At zero skewness the impact-parameter transform `q(x, b) = impactParameterTransform H i x b` of a
generalized parton distribution is a function of the rescaled transverse position
`b = b⊥ / (2π)` at fixed momentum fraction `x`
(`EpsilonEridani.Particles.Parton.GPD.ImpactParameter`; see the Convention section below). Under
the positive-definiteness hypothesis of `impactParameterTransform_nonneg` it is non-negative, the
distribution of the struck parton in the transverse plane; in general (for `gpdE`, say) it is
signed. The mean squared transverse radius `⟨b⊥²⟩(x)` of the parton at that momentum fraction,
the `x`-dependent size of the hadron, is `(2π)²` times the normalised second moment of `q`.
This module defines it and proves that it is fixed by the slope of `H(x, 0, t)` at `t = 0`:

`⟨b⊥²⟩(x) = 4 ∂ₜ log H(x, 0, t) |_{t = 0}`.

The derivative is taken in `t ≤ 0`, the spacelike values at which the distribution is sampled,
from the physical side. Written in the positive variable `Δ⊥² = -t` it is
`⟨b⊥²⟩(x) = -4 ∂ log H / ∂Δ⊥²` (Burkardt).

## Convention

The transform uses Mathlib's Fourier convention `exp(-2πi ⟪Δ, b⟫)`, so its position variable `b`
is the physical impact parameter divided by `2π`. The radius `meanSquareTransverseRadius` is
stated in the physical impact parameter, `(2π)² ∫ ‖b‖² q / ∫ q`; this is where the factor `4`
of the slope formula comes from, independently of the convention.

## Main definitions

* `GPD.impactParameterSecondMoment H i x`: the second moment `∫ d²b ‖b‖² q(x, b)`.
* `GPD.meanSquareTransverseRadius H i x`: the mean squared transverse radius `⟨b⊥²⟩(x)` in the
  physical impact parameter.

## Main results

* `integrable_impactParameterTransform_of_integrable_norm_sq_mul`: an integrable profile whose
  transform has a finite second moment has an integrable transform.
* `hasDerivWithinAt_gpd_zeroSkewness`, `derivWithin_gpd_zeroSkewness`: the `t`-slope of
  `t ↦ H(x, 0, t)` at `t = 0` is `π²` times the second moment. The hypotheses are the
  integrability of the profile and of the second moment of the transform, and continuity of the
  profile near `Δ⊥ = 0`.
* `hasDerivWithinAt_log_gpd_zeroSkewness` and
  `meanSquareTransverseRadius_eq_four_mul_derivWithin_log`: the radius is four times the
  logarithmic `t`-slope of `t ↦ H(x, 0, t)` at `t = 0`, when `H(x, 0, 0) ≠ 0`.
* `impactParameterSecondMoment_nonneg`, `meanSquareTransverseRadius_nonneg`: under the
  positive-definiteness hypothesis that makes the transform a density, the second moment and the
  radius are non-negative.
* `meanSquareTransverseRadius_eq_div_forward`: the radius normalised by the forward value
  `H(x, 0, 0)`.
* `impactParameterSecondMoment_of_exp`, `meanSquareTransverseRadius_of_exp`: for the exponential
  profile `H(x, 0, t) = q e^{B t}` the second moment is `q B / π²` and the radius is `4 B`.

## Implementation notes

The slope is obtained as the limit `t → 0⁻` under the integral sign in the cosine form of Fourier
inversion (`integral_cos_mul_impactParameterTransform`), along the two coordinate axes of the
transverse plane, so that the two second moments `∫ b₀² q` and `∫ b₁² q` add up to `∫ ‖b‖² q`. The
domination comes from `1 - cos (2y) = 2 y² sinc² y` with `|sinc| ≤ 1`. The same slope relation
for a radial profile written as a one-dimensional Hankel-type transform is
`EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Slope`; the transform here is the
two-dimensional Fourier transform on the transverse plane, so the argument is made on the plane.

## References

* M. Burkardt, *Impact parameter space interpretation for generalized parton distributions*,
  Int. J. Mod. Phys. A **18** (2003) 173 (arXiv:hep-ph/0207047), §2.
* M. Diehl, *Generalized parton distributions in impact parameter space*, Eur. Phys. J. C **25**
  (2002) 223 (arXiv:hep-ph/0205208).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexOrder

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GPD

open GTMD (Transverse)

variable {Flavor : Type} {H : Gpd Flavor} {i : Flavor} {x : ℝ}

/-! ### The second moment and the radius -/

/-- The second moment `∫ d²b ‖b‖² q(x, b)` of the impact-parameter transform of a GPD, in the
position variable of `impactParameterTransform` (the physical impact parameter divided by
`2π`). -/
def impactParameterSecondMoment (H : Gpd Flavor) (i : Flavor) (x : ℝ) : ℝ :=
  ∫ b, ‖b‖ ^ 2 * impactParameterTransform H i x b

lemma impactParameterSecondMoment_def (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    impactParameterSecondMoment H i x = ∫ b, ‖b‖ ^ 2 * impactParameterTransform H i x b :=
  (rfl)

/-- The mean squared transverse radius `⟨b⊥²⟩(x)` of the parton at momentum fraction `x`: the
second moment of the impact-parameter transform divided by its normalisation `∫ q`, in the
physical impact parameter `2π b`. It is the mean of `b⊥²` when the transform is a density (under
the hypothesis of `impactParameterTransform_nonneg`); for a signed transform it is only a
normalised second moment, and it is `0` when `∫ q = 0`. -/
def meanSquareTransverseRadius (H : Gpd Flavor) (i : Flavor) (x : ℝ) : ℝ :=
  (2 * π) ^ 2 * impactParameterSecondMoment H i x / ∫ b, impactParameterTransform H i x b

lemma meanSquareTransverseRadius_def (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    meanSquareTransverseRadius H i x =
      (2 * π) ^ 2 * impactParameterSecondMoment H i x / ∫ b, impactParameterTransform H i x b :=
  (rfl)

/-- The mean squared transverse radius normalised by the forward value `H(x, 0, 0)`, under the
hypotheses of `integral_impactParameterTransform`. -/
theorem meanSquareTransverseRadius_eq_div_forward
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x))
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    meanSquareTransverseRadius H i x =
      (2 * π) ^ 2 * impactParameterSecondMoment H i x / H i x 0 0 := by
  rw [meanSquareTransverseRadius_def, integral_impactParameterTransform hint hFint h0]

/-- Under the positive-definiteness hypothesis of `impactParameterTransform_nonneg`, the second
moment is non-negative. -/
theorem impactParameterSecondMoment_nonneg
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile H i x (a - b))
    (hcont : Continuous (zeroSkewnessProfile H i x)) :
    0 ≤ impactParameterSecondMoment H i x :=
  integral_nonneg fun b => mul_nonneg (sq_nonneg _) (impactParameterTransform_nonneg hpd hcont b)

/-- Under the positive-definiteness hypothesis of `impactParameterTransform_nonneg`, the mean
squared transverse radius is non-negative. -/
theorem meanSquareTransverseRadius_nonneg
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile H i x (a - b))
    (hcont : Continuous (zeroSkewnessProfile H i x)) :
    0 ≤ meanSquareTransverseRadius H i x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (impactParameterSecondMoment_nonneg hpd hcont))
    (integral_nonneg fun b => impactParameterTransform_nonneg hpd hcont b)

/-! ### The slope at `t = 0` -/

/-- The slope quotient of the cosine transform along the two coordinate axes, written with
`sinc`. -/
private lemma integral_sinc_sq_mul_eq {ρ : Transverse → ℝ} (hρ : Integrable ρ) {u : ℝ}
    (hu : u ≠ 0) :
    ∫ b, π ^ 2 * (b 0 ^ 2 * sinc (π * u * b 0) ^ 2 + b 1 ^ 2 * sinc (π * u * b 1) ^ 2) * ρ b =
      ((2 * ∫ b, ρ b) - (∫ b, cos (2 * π * (u * b 0)) * ρ b) -
        ∫ b, cos (2 * π * (u * b 1)) * ρ b) / (2 * u ^ 2) := by
  have hcos (j : Fin 2) : Integrable fun b : Transverse => cos (2 * π * (u * b j)) * ρ b :=
    hρ.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun b => by
      simpa only [norm_eq_abs] using abs_cos_le_one _)
  have hsub : Integrable fun b => 2 * ρ b - cos (2 * π * (u * b 0)) * ρ b :=
    (hρ.const_mul 2).sub (hcos 0)
  rw [← integral_const_mul, ← integral_sub (hρ.const_mul 2) (hcos 0), ← integral_sub hsub (hcos 1),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  have h (j : Fin 2) : cos (2 * π * (u * b j)) =
      1 - 2 * (π * u * b j) ^ 2 * sinc (π * u * b j) ^ 2 := by
    -- `1 - cos (2 y) = 2 sin² y = 2 y² sinc² y`.
    rw [show 2 * π * (u * b j) = 2 * (π * u * b j) by ring, cos_two_mul_eq_one_sub, ← mul_sinc]
    ring
  simp only [h]
  field_simp
  ring

/-- Dominated convergence for the `sinc` form of the slope quotient: as `u → 0` it tends to
`π² ∫ ‖b‖² ρ`. -/
private lemma tendsto_integral_sinc_sq_mul {ρ : Transverse → ℝ} (hρ : AEStronglyMeasurable ρ)
    (hmom : Integrable fun b => ‖b‖ ^ 2 * ρ b) :
    Tendsto (fun u : ℝ => ∫ b, π ^ 2 *
        (b 0 ^ 2 * sinc (π * u * b 0) ^ 2 + b 1 ^ 2 * sinc (π * u * b 1) ^ 2) * ρ b)
      (𝓝 0) (𝓝 (π ^ 2 * ∫ b, ‖b‖ ^ 2 * ρ b)) := by
  -- The weight `π² (b₀² sinc² (π u b₀) + b₁² sinc² (π u b₁))`, jointly continuous in `(u, b)`.
  have hw : Continuous fun p : ℝ × Transverse => π ^ 2 *
      (p.2 0 ^ 2 * sinc (π * p.1 * p.2 0) ^ 2 + p.2 1 ^ 2 * sinc (π * p.1 * p.2 1) ^ 2) := by
    have h₀ : Continuous fun p : ℝ × Transverse => sinc (π * p.1 * p.2 0) :=
      continuous_sinc.comp (by fun_prop)
    have h₁ : Continuous fun p : ℝ × Transverse => sinc (π * p.1 * p.2 1) :=
      continuous_sinc.comp (by fun_prop)
    fun_prop
  have h0 : ∫ b : Transverse, π ^ 2 *
      (b 0 ^ 2 * sinc (π * 0 * b 0) ^ 2 + b 1 ^ 2 * sinc (π * 0 * b 1) ^ 2) * ρ b =
      π ^ 2 * ∫ b, ‖b‖ ^ 2 * ρ b := by
    rw [← integral_const_mul]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_assoc]
  rw [← h0]
  refine (continuousAt_of_dominated (bound := fun b => π ^ 2 * ‖‖b‖ ^ 2 * ρ b‖)
    (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ae_of_all _ fun b => ?_)
    (hmom.norm.const_mul _) (ae_of_all _ fun b => ?_)).tendsto
  · exact (hw.comp (by fun_prop : Continuous fun b : Transverse => (u, b))).aestronglyMeasurable.mul
      hρ
  · -- Each `sinc²` is at most `1`, so the weight is at most `b₀² + b₁² = ‖b‖²`.
    have hle (j : Fin 2) : b j ^ 2 * sinc (π * u * b j) ^ 2 ≤ b j ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (sq_le_one_iff_abs_le_one _ |>.2 (abs_sinc_le_one _))
    have hnn (j : Fin 2) : 0 ≤ b j ^ 2 * sinc (π * u * b j) ^ 2 := by positivity
    simp only [norm_mul, norm_pow, norm_of_nonneg pi_pos.le,
      norm_of_nonneg (add_nonneg (hnn 0) (hnn 1)), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, norm_of_nonneg (add_nonneg (sq_nonneg (b 0)) (sq_nonneg (b 1))),
      mul_assoc (π ^ 2)]
    gcongr
    exacts [hle 0, hle 1]
  · exact (hw.comp (by fun_prop : Continuous fun u : ℝ => (u, b))).continuousAt.mul
      continuousAt_const

/-- An integrable zero-skewness profile whose impact-parameter transform has a finite second
moment has an integrable transform. -/
theorem integrable_impactParameterTransform_of_integrable_norm_sq_mul
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b) :
    Integrable (impactParameterTransform H i x) :=
  (continuous_impactParameterTransform hint).locallyIntegrable
    |>.integrable_of_integrable_norm_pow_smul 2 hmom

/-- **The `t`-slope is the second moment.** If the zero-skewness profile is integrable, its
impact-parameter transform has a finite second moment, and the profile is continuous near
`Δ⊥ = 0`, then `t ↦ H(x, 0, t)` has derivative `π² ∫ d²b ‖b‖² q(x, b)` at `t = 0` within the
spacelike half-line `t ≤ 0`. -/
theorem hasDerivWithinAt_gpd_zeroSkewness
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) :
    HasDerivWithinAt (H i x 0) (π ^ 2 * impactParameterSecondMoment H i x) (Iic 0) 0 := by
  have hFint := integrable_impactParameterTransform_of_integrable_norm_sq_mul hint hmom
  set ρ := impactParameterTransform H i x
  -- Along each coordinate axis, `H(x, 0, t)` is the cosine transform of `ρ` at `√(-t) eⱼ`.
  have hrep (j : Fin 2) : ∀ᶠ t in 𝓝[<] 0, H i x 0 t = ∫ b, cos (2 * π * (√(-t) * b j)) * ρ b := by
    have hΔ : Tendsto (fun t : ℝ => √(-t) • EuclideanSpace.single j (1 : ℝ)) (𝓝[<] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => √(-t) • EuclideanSpace.single j (1 : ℝ) := by fun_prop
      simpa using hc.continuousWithinAt.tendsto (s := Iio 0) (x := 0)
    filter_upwards [hΔ.eventually hcont, self_mem_nhdsWithin] with t ht ht0
    have hn : -‖√(-t) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = t := by
      simp [norm_smul, sq_sqrt (neg_nonneg.2 ht0.le)]
    have h := integral_cos_mul_impactParameterTransform hint hFint ht
    simp only [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, hn] at h
    rw [← h]
    simp [ρ]
  -- At `t = 0` the cosine transform is the normalisation of `ρ`.
  have hnorm : H i x 0 0 = ∫ b, ρ b :=
    (integral_impactParameterTransform hint hFint hcont.self_of_nhds).symm
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
  have hsqrt : Tendsto (fun t : ℝ => √(-t)) (𝓝[<] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => √(-t) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ((tendsto_integral_sinc_sq_mul hFint.1 hmom).comp hsqrt).congr' ?_
  filter_upwards [hrep 0, hrep 1, self_mem_nhdsWithin] with t h0 h1 ht
  have hu : √(-t) ≠ 0 := (sqrt_pos.2 (neg_pos.2 ht)).ne'
  rw [Function.comp_apply, integral_sinc_sq_mul_eq hFint hu, ← h0, ← h1, ← hnorm,
    sq_sqrt (neg_nonneg.2 ht.le), slope_def_field, sub_zero]
  field_simp
  ring

/-- The `t`-slope of `H(x, 0, t)` at `t = 0`, as a `derivWithin` on the spacelike half-line,
under the hypotheses of `hasDerivWithinAt_gpd_zeroSkewness`. -/
theorem derivWithin_gpd_zeroSkewness
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) :
    derivWithin (H i x 0) (Iic 0) 0 = π ^ 2 * impactParameterSecondMoment H i x :=
  (hasDerivWithinAt_gpd_zeroSkewness hint hmom hcont).derivWithin
    (uniqueDiffWithinAt_Iic 0)

/-- **The radius is four times the logarithmic slope.** Under the hypotheses of
`hasDerivWithinAt_gpd_zeroSkewness` and `H(x, 0, 0) ≠ 0`, the function
`t ↦ log H(x, 0, t)` has derivative `⟨b⊥²⟩(x) / 4` at `t = 0` within `t ≤ 0`. -/
theorem hasDerivWithinAt_log_gpd_zeroSkewness
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (h0 : H i x 0 0 ≠ 0) :
    HasDerivWithinAt (fun t => log (H i x 0 t)) (meanSquareTransverseRadius H i x / 4)
      (Iic 0) 0 := by
  convert (hasDerivWithinAt_gpd_zeroSkewness hint hmom hcont).log h0 using 1
  rw [meanSquareTransverseRadius_eq_div_forward hint
    (integrable_impactParameterTransform_of_integrable_norm_sq_mul hint hmom) hcont.self_of_nhds]
  ring

/-- **The radius is four times the logarithmic slope**, as a `derivWithin`:
`⟨b⊥²⟩(x) = 4 ∂ₜ log H(x, 0, t) |_{t = 0}`, the derivative taken within `t ≤ 0`. -/
theorem meanSquareTransverseRadius_eq_four_mul_derivWithin_log
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (h0 : H i x 0 0 ≠ 0) :
    meanSquareTransverseRadius H i x = 4 * derivWithin (fun t => log (H i x 0 t)) (Iic 0) 0 := by
  rw [(hasDerivWithinAt_log_gpd_zeroSkewness hint hmom hcont h0).derivWithin
    (uniqueDiffWithinAt_Iic 0)]
  ring

/-! ### The exponential `t`-profile -/

variable {q B : ℝ}

/-- For an exponential `t`-profile `H(x, 0, t) = q e^{B t}` with slope `B > 0`, the Gaussian
impact-parameter transform has a finite second moment. -/
theorem integrable_norm_sq_mul_impactParameterTransform_of_exp (hB : 0 < B)
    (hH : ∀ t ≤ 0, H i x 0 t = q * exp (B * t)) :
    Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b := by
  have hg := (SchwartzMap.gaussian (V := Transverse) (b := ((π ^ 2 / B : ℝ) : ℂ))
    (by simp only [Complex.ofReal_re]; positivity)).integrable_pow_mul volume 2
  refine (hg.const_mul (q * (π / B))).congr (ae_of_all _ fun b => ?_)
  simp only [SchwartzMap.gaussian_apply, impactParameterTransform_eq_of_exp hB hH,
    Complex.norm_exp]
  have he : -((π ^ 2 / B : ℝ) : ℂ) * (‖b‖ : ℂ) ^ 2 = ((-(π ^ 2 * ‖b‖ ^ 2 / B) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.ofReal_re]
  ring

/-- For an exponential `t`-profile `H(x, 0, t) = q e^{B t}` with slope `B > 0`, the second moment
of the impact-parameter transform is `q B / π²`. -/
theorem impactParameterSecondMoment_of_exp (hB : 0 < B)
    (hH : ∀ t ≤ 0, H i x 0 t = q * exp (B * t)) :
    impactParameterSecondMoment H i x = q * B / π ^ 2 := by
  have h₁ := hasDerivWithinAt_gpd_zeroSkewness (integrable_zeroSkewnessProfile_of_exp hB hH)
    (integrable_norm_sq_mul_impactParameterTransform_of_exp hB hH)
    (Eventually.of_forall fun _ => (continuous_zeroSkewnessProfile_of_exp hH).continuousAt)
  have h₂ : HasDerivWithinAt (H i x 0) (q * B) (Iic 0) 0 := by
    have h : HasDerivAt (fun t => q * exp (B * t)) (q * B) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul B).exp.const_mul q
    exact h.hasDerivWithinAt.congr (fun t ht => hH t ht) (hH 0 le_rfl)
  have h := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h₁ h₂
  field_simp
  linarith

/-- For an exponential `t`-profile `H(x, 0, t) = q e^{B t}` with `q ≠ 0` and slope `B > 0`, the
mean squared transverse radius is `4 B`: four times the logarithmic `t`-slope `B`. -/
theorem meanSquareTransverseRadius_of_exp (hq : q ≠ 0) (hB : 0 < B)
    (hH : ∀ t ≤ 0, H i x 0 t = q * exp (B * t)) :
    meanSquareTransverseRadius H i x = 4 * B := by
  rw [meanSquareTransverseRadius_eq_div_forward (integrable_zeroSkewnessProfile_of_exp hB hH)
    (integrable_impactParameterTransform_of_exp hB hH)
    (continuous_zeroSkewnessProfile_of_exp hH).continuousAt,
    impactParameterSecondMoment_of_exp hB hH, hH 0 le_rfl, mul_zero, exp_zero, mul_one]
  field_simp
  ring

end GPD
end Parton
end Particles
end EpsilonEridani
