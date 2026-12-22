/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.ImpactParameter
import EpsilonEridani.Mathematics.MeasureTheory.Integral.AsymptoticsExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.DominatedConvergenceExtensions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Group.Order
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Real.Sqrt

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
is the physical impact parameter divided by `2π`. The radius `transverseRadiusSq` is
stated in the physical impact parameter, `(2π)² ∫ ‖b‖² q / ∫ q`. This cancels the `π²` of
Mathlib's convention, so the slope relation has the convention-independent coefficient `4`: the
Taylor factor `1 / 2` times the two transverse dimensions (`∫ b_j² q = ½ ∫ ‖b‖² q` for each
axis `j`).

## Main definitions

* `GPD.impactParameterSecondMoment H i x`: the second moment `∫ d²b ‖b‖² q(x, b)`.
* `GPD.transverseRadiusSq H i x`: the mean squared transverse radius `⟨b⊥²⟩(x)` in the
  physical impact parameter.

## Main results

* `integrable_impactParameterTransform_of_integrable_norm_sq_mul`,
  `integrable_sq_apply_mul_impactParameterTransform`: a transform with a finite second moment is
  integrable, and so are its coordinate moments `bⱼ² q`.
* `integrable_cos_mul_impactParameterTransform`: an integrable transform stays integrable
  against a cosine phase `cos (f b)`.
* `integral_one_sub_cos_mul_impactParameterTransform`: Fourier inversion relative to the
  forward value, `∫ d²b (1 - cos(2π ⟪b, Δ⊥⟫)) q(x, b) = H(x, 0, 0) - H(x, 0, -‖Δ⊥‖²)`.
* `eventually_integral_cos_mul_impactParameterTransform`,
  `eventually_integral_one_sub_cos_mul_impactParameterTransform`: Fourier inversion along a
  coordinate axis, `∫ d²b cos(2π √(-t) bⱼ) q(x, b) = H(x, 0, t)` for `t < 0` near `0`, and its
  difference from the forward value.
* `hasDerivWithinAt_gpd_zero_skewness`, `derivWithin_gpd_zero_skewness`: the `t`-slope of
  `t ↦ H(x, 0, t)` at `t = 0` is `π²` times the second moment. The hypotheses are the
  integrability of the profile and of the second moment of the transform, and continuity of the
  profile near `Δ⊥ = 0`.
* `hasDerivWithinAt_log_gpd_zero_skewness` and
  `transverseRadiusSq_eq_four_mul_derivWithin_log`: the radius is four times the
  logarithmic `t`-slope of `t ↦ H(x, 0, t)` at `t = 0`, when `H(x, 0, 0) ≠ 0`.
* `abs_gpd_zero_skewness_sub_le`: the Lipschitz bound
  `|H(x, 0, -‖Δ⊥‖²) - H(x, 0, 0)| ≤ 2π² ‖Δ⊥‖² ∫ d²b ‖b‖² |q(x, b)|`, which lets the slope pass under
  an integral over `x` (`EpsilonEridani.Particles.Parton.GPD.ChargeRadius`).
  `abs_gpd_zero_skewness_sub_le_of_nonpos` is its form in `t = -‖Δ⊥‖² ≤ 0`.
* `impactParameterSecondMoment_nonneg`, `transverseRadiusSq_nonneg`: if the transform is
  non-negative almost everywhere — in particular under the positive-definiteness hypothesis
  that makes it a density — the second moment and the radius are non-negative.
* `transverseRadiusSq_eq_div_forward`: the radius normalised by the forward value
  `H(x, 0, 0)`.
* `impactParameterSecondMoment_of_exp`, `transverseRadiusSq_of_exp`: for the exponential
  profile `H(x, 0, t) = q e^{B t}` the second moment is `q B / π²` and the radius is `4 B`.

## Implementation notes

The slope is obtained as the limit `t → 0⁻` under the integral sign in the cosine form of Fourier
inversion (`integral_cos_mul_impactParameterTransform`), along the two coordinate axes of the
transverse plane, so that the two second moments `∫ b₀² q` and `∫ b₁² q` add up to `∫ ‖b‖² q`.
Along each axis the limit is the second-order limit of a cosine integral
(`MeasureTheory.tendsto_integral_one_sub_cos_mul_mul_div_sq`), which needs only the second
moment. The same slope relation for a radial profile written as a one-dimensional Hankel-type
transform is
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
`2π`). It is the Bochner integral, so it is `0` when `‖b‖² q` is not integrable; the slope
theorems below assume that integrability as their `hmom` hypothesis. -/
def impactParameterSecondMoment (H : Gpd Flavor) (i : Flavor) (x : ℝ) : ℝ :=
  ∫ b, ‖b‖ ^ 2 * impactParameterTransform H i x b

lemma impactParameterSecondMoment_def (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    impactParameterSecondMoment H i x = ∫ b, ‖b‖ ^ 2 * impactParameterTransform H i x b :=
  (rfl)

/-- The mean squared transverse radius `⟨b⊥²⟩(x)` of the parton at momentum fraction `x`: the
second moment of the impact-parameter transform divided by its normalisation `∫ q`, in the
physical impact parameter `2π b`. It is the mean of `b⊥²` when the transform is a density (under
the hypothesis of `impactParameterTransform_nonneg`) with finite second moment, that is with
`‖b‖² q` integrable (the `hmom` hypothesis of the slope theorems); for a signed transform it is
only a normalised second moment. It is `0` when `∫ q = 0`, and also when `‖b‖² q` is not
integrable, where `impactParameterSecondMoment` is `0` rather than infinite. -/
def transverseRadiusSq (H : Gpd Flavor) (i : Flavor) (x : ℝ) : ℝ :=
  (2 * π) ^ 2 * impactParameterSecondMoment H i x / ∫ b, impactParameterTransform H i x b

lemma transverseRadiusSq_def (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    transverseRadiusSq H i x =
      (2 * π) ^ 2 * impactParameterSecondMoment H i x / ∫ b, impactParameterTransform H i x b :=
  (rfl)

/-- The mean squared transverse radius normalised by the forward value `H(x, 0, 0)`, under the
hypotheses of `integral_impactParameterTransform`. -/
theorem transverseRadiusSq_eq_div_forward
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x))
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    transverseRadiusSq H i x =
      (2 * π) ^ 2 * impactParameterSecondMoment H i x / H i x 0 0 := by
  rw [transverseRadiusSq_def, integral_impactParameterTransform hint hFint h0]

/-- If the impact-parameter transform is non-negative almost everywhere — for instance under the
positive-definiteness hypothesis of `impactParameterTransform_nonneg`, which gives it pointwise
— the second moment is non-negative. -/
theorem impactParameterSecondMoment_nonneg
    (hq : ∀ᵐ b ∂volume, 0 ≤ impactParameterTransform H i x b) :
    0 ≤ impactParameterSecondMoment H i x :=
  integral_nonneg_of_ae (hq.mono fun b hb => mul_nonneg (sq_nonneg ‖b‖) hb)

/-- If the impact-parameter transform is non-negative almost everywhere — for instance under the
positive-definiteness hypothesis of `impactParameterTransform_nonneg`, which gives it pointwise
— the mean squared transverse radius is non-negative. -/
theorem transverseRadiusSq_nonneg
    (hq : ∀ᵐ b ∂volume, 0 ≤ impactParameterTransform H i x b) :
    0 ≤ transverseRadiusSq H i x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (impactParameterSecondMoment_nonneg hq))
    (integral_nonneg_of_ae hq)

/-! ### The slope at `t = 0` -/

/-- An impact-parameter transform with a finite second moment is integrable. No integrability
of the profile is needed: the transform of a non-integrable profile is identically zero. -/
theorem integrable_impactParameterTransform_of_integrable_norm_sq_mul
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b) :
    Integrable (impactParameterTransform H i x) := by
  by_cases hint : Integrable (zeroSkewnessProfile H i x)
  · exact (continuous_impactParameterTransform hint).locallyIntegrable
      |>.integrable_of_integrable_norm_pow_smul 2 (by simpa only [smul_eq_mul] using hmom)
  · simp only [funext (impactParameterTransform_def H i x),
      Real.fourier_eq_zero_of_not_integrable hint, Pi.zero_apply, Complex.zero_re]
    exact integrable_zero _ _ _

/-- An integrable impact-parameter transform stays integrable against a cosine phase:
`b ↦ cos (f b) q(x, b)` is integrable for any a.e.-strongly measurable phase `f`, since
`|cos| ≤ 1`. -/
theorem integrable_cos_mul_impactParameterTransform
    (hFint : Integrable (impactParameterTransform H i x)) {f : Transverse → ℝ}
    (hf : AEStronglyMeasurable f) :
    Integrable fun b => cos (f b) * impactParameterTransform H i x b :=
  hFint.bdd_mul (c := 1) (continuous_cos.comp_aestronglyMeasurable hf) (ae_of_all _ fun b => by
    simpa only [norm_eq_abs] using abs_cos_le_one _)

/-- A finite second moment `∫ ‖b‖² q` of the impact-parameter transform bounds each coordinate
moment: `b ↦ bⱼ² q(x, b)` is integrable. -/
theorem integrable_sq_apply_mul_impactParameterTransform
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b) (j : Fin 2) :
    Integrable fun b : Transverse => b j ^ 2 * impactParameterTransform H i x b := by
  have hc : Continuous fun b : Transverse => b j ^ 2 := by fun_prop
  refine hmom.mono (hc.aestronglyMeasurable.mul
    (integrable_impactParameterTransform_of_integrable_norm_sq_mul hmom).1)
    (ae_of_all _ fun b => ?_)
  have hb : b j ^ 2 ≤ ‖b‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le b j) 2
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs, abs_norm]
  gcongr

/-- **Inversion relative to the forward value.** If the zero-skewness profile is integrable and
continuous at `0` and at `Δ⊥`, and its impact-parameter transform is integrable, then
`∫ d²b (1 - cos(2π ⟪b, Δ⊥⟫)) q(x, b) = H(x, 0, 0) - H(x, 0, -‖Δ⊥‖²)`. -/
theorem integral_one_sub_cos_mul_impactParameterTransform
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x)) {Δ : Transverse}
    (hΔ : ContinuousAt (zeroSkewnessProfile H i x) Δ)
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    ∫ b, (1 - cos (2 * π * ⟪b, Δ⟫_ℝ)) * impactParameterTransform H i x b =
      H i x 0 0 - H i x 0 (-‖Δ‖ ^ 2) := by
  have hcos := integrable_cos_mul_impactParameterTransform hFint
    (f := fun b => 2 * π * ⟪b, Δ⟫_ℝ) (by fun_prop)
  simp only [one_sub_mul]
  rw [integral_sub hFint hcos, integral_cos_mul_impactParameterTransform hint hFint hΔ,
    integral_impactParameterTransform hint hFint h0]

/-- On the spacelike half-line `t ≤ 0`, the axis vector `√(-t) eⱼ` has `‖√(-t) eⱼ‖² = -t`. -/
private lemma norm_sqrt_neg_smul_single_sq {t : ℝ} (ht : t ≤ 0) (j : Fin 2) :
    ‖√(-t) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = -t := by
  simp [norm_smul, sq_sqrt (neg_nonneg.2 ht)]

/-- The coordinate axis `Δ⊥ = √(-t) eⱼ`: for `t < 0` close to `0`, the profile is continuous at
it (given continuity near `0`), `-‖Δ⊥‖² = t`, and `2π ⟪b, Δ⊥⟫ = 2π √(-t) bⱼ`. -/
private lemma eventually_axis_impactParameter
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (j : Fin 2) :
    ∀ᶠ t in 𝓝[<] 0,
      ContinuousAt (zeroSkewnessProfile H i x) (√(-t) • EuclideanSpace.single j (1 : ℝ)) ∧
      -‖√(-t) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = t ∧
      ∀ b : Transverse,
        2 * π * ⟪b, √(-t) • EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 2 * π * √(-t) * b j := by
  have hΔ : Tendsto (fun t : ℝ => √(-t) • EuclideanSpace.single j (1 : ℝ)) (𝓝[<] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => √(-t) • EuclideanSpace.single j (1 : ℝ) := by fun_prop
    simpa using hc.continuousWithinAt.tendsto (s := Iio 0) (x := 0)
  filter_upwards [hΔ.eventually hcont, self_mem_nhdsWithin] with t ht ht0
  refine ⟨ht, by rw [norm_sqrt_neg_smul_single_sq ht0.le, neg_neg], fun b => ?_⟩
  -- `EuclideanSpace.inner_single_right` leaves a `conj`, trivial on `ℝ`.
  simp only [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
    mul_assoc]

/-- **Inversion along a coordinate axis.** Under the hypotheses of
`fourierInv_impactParameterTransform_apply` near `Δ⊥ = 0`, for `t < 0` close to `0` the value
`H(x, 0, t)` is the cosine transform of `q` at `Δ = √(-t) eⱼ`:
`∫ d²b cos(2π √(-t) bⱼ) q(x, b) = H(x, 0, t)`. -/
theorem eventually_integral_cos_mul_impactParameterTransform
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x))
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (j : Fin 2) :
    ∀ᶠ t in 𝓝[<] 0,
      ∫ b, cos (2 * π * √(-t) * b j) * impactParameterTransform H i x b = H i x 0 t := by
  filter_upwards [eventually_axis_impactParameter hcont j] with t ⟨ht, hn, hb⟩
  simpa only [hb, hn] using integral_cos_mul_impactParameterTransform hint hFint ht

/-- Fourier inversion along a coordinate axis, relative to the forward value: under the
hypotheses of `eventually_integral_cos_mul_impactParameterTransform`, for `t < 0` close to `0`,
`∫ d²b (1 - cos(2π √(-t) bⱼ)) q(x, b) = H(x, 0, 0) - H(x, 0, t)`. This is
`integral_one_sub_cos_mul_impactParameterTransform` at `Δ⊥ = √(-t) eⱼ`. -/
theorem eventually_integral_one_sub_cos_mul_impactParameterTransform
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x))
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (j : Fin 2) :
    ∀ᶠ t in 𝓝[<] 0, ∫ b, (1 - cos (2 * π * √(-t) * b j)) * impactParameterTransform H i x b =
      H i x 0 0 - H i x 0 t := by
  filter_upwards [eventually_axis_impactParameter hcont j] with t ⟨ht, hn, hb⟩
  simpa only [hb, hn] using
    integral_one_sub_cos_mul_impactParameterTransform hint hFint ht hcont.self_of_nhds

/-- **The `t`-slope is the second moment.** If the zero-skewness profile is integrable, its
impact-parameter transform has a finite second moment, and the profile is continuous near
`Δ⊥ = 0`, then `t ↦ H(x, 0, t)` has derivative `π² ∫ d²b ‖b‖² q(x, b)` at `t = 0` within the
spacelike half-line `t ≤ 0`. -/
theorem hasDerivWithinAt_gpd_zero_skewness
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) :
    HasDerivWithinAt (H i x 0) (π ^ 2 * impactParameterSecondMoment H i x) (Iic 0) 0 := by
  have hFint := integrable_impactParameterTransform_of_integrable_norm_sq_mul hmom
  -- Along the axis `j`, `(H(x, 0, 0) - H(x, 0, t)) / (-t)` is `4π²` times the second-order cosine
  -- quotient of `q` with `f b = bⱼ` at `u = 2π √(-t)`, which tends to `∫ bⱼ² q / 2`.
  have hu : Tendsto (fun t : ℝ => 2 * π * √(-t)) (𝓝[<] 0) (𝓝[≠] 0) := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
    exact ((Real.tendsto_mul_sqrt_nhdsGT_zero two_pi_pos).comp hn).mono_right
      (nhdsGT_le_nhdsNE 0)
  have hlim (j : Fin 2) := (tendsto_integral_one_sub_cos_mul_mul_div_sq (μ := volume)
    (f := fun b : Transverse => b j) (by fun_prop)
    (integrable_sq_apply_mul_impactParameterTransform hmom j)).comp hu
  -- The two axes together give the second moment: `b₀² + b₁² = ‖b‖²`.
  have hval : 4 * π ^ 2 * (((∫ b, b 0 ^ 2 * impactParameterTransform H i x b) / 2 +
      (∫ b, b 1 ^ 2 * impactParameterTransform H i x b) / 2) / 2) =
      π ^ 2 * impactParameterSecondMoment H i x := by
    rw [impactParameterSecondMoment_def, ← add_div, ← integral_add
      (integrable_sq_apply_mul_impactParameterTransform hmom 0)
      (integrable_sq_apply_mul_impactParameterTransform hmom 1)]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_mul]
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, ← hval]
  refine ((((hlim 0).add (hlim 1)).div_const 2).const_mul (4 * π ^ 2)).congr' ?_
  filter_upwards [eventually_integral_one_sub_cos_mul_impactParameterTransform hint hFint hcont 0,
    eventually_integral_one_sub_cos_mul_impactParameterTransform hint hFint hcont 1,
    self_mem_nhdsWithin] with t h0 h1 ht
  simp only [Function.comp_apply]
  rw [h0, h1, mul_pow, sq_sqrt (neg_nonneg.2 ht.le), slope_def_field, sub_zero]
  have ht' : t ≠ 0 := ht.ne
  field_simp
  ring

/-- The `t`-slope of `H(x, 0, t)` at `t = 0`, as a `derivWithin` on the spacelike half-line,
under the hypotheses of `hasDerivWithinAt_gpd_zero_skewness`. -/
theorem derivWithin_gpd_zero_skewness
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) :
    derivWithin (H i x 0) (Iic 0) 0 = π ^ 2 * impactParameterSecondMoment H i x :=
  (hasDerivWithinAt_gpd_zero_skewness hint hmom hcont).derivWithin
    (uniqueDiffWithinAt_Iic 0)

/-- **The radius is four times the logarithmic slope.** Under the hypotheses of
`hasDerivWithinAt_gpd_zero_skewness` and `H(x, 0, 0) ≠ 0`, the function
`t ↦ log H(x, 0, t)` has derivative `⟨b⊥²⟩(x) / 4` at `t = 0` within `t ≤ 0`. -/
theorem hasDerivWithinAt_log_gpd_zero_skewness
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (h0 : H i x 0 0 ≠ 0) :
    HasDerivWithinAt (fun t => log (H i x 0 t)) (transverseRadiusSq H i x / 4)
      (Iic 0) 0 := by
  convert (hasDerivWithinAt_gpd_zero_skewness hint hmom hcont).log h0 using 1
  rw [transverseRadiusSq_eq_div_forward hint
    (integrable_impactParameterTransform_of_integrable_norm_sq_mul hmom) hcont.self_of_nhds]
  ring

/-- **The radius is four times the logarithmic slope**, as a `derivWithin`:
`⟨b⊥²⟩(x) = 4 ∂ₜ log H(x, 0, t) |_{t = 0}`, the derivative taken within `t ≤ 0`. -/
theorem transverseRadiusSq_eq_four_mul_derivWithin_log
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᶠ Δ in 𝓝 0, ContinuousAt (zeroSkewnessProfile H i x) Δ) (h0 : H i x 0 0 ≠ 0) :
    transverseRadiusSq H i x = 4 * derivWithin (fun t => log (H i x 0 t)) (Iic 0) 0 := by
  rw [(hasDerivWithinAt_log_gpd_zero_skewness hint hmom hcont h0).derivWithin
    (uniqueDiffWithinAt_Iic 0)]
  ring

/-- **A Lipschitz bound at `t = 0`.** If the zero-skewness profile is integrable, its
impact-parameter transform has a finite second moment, and the profile is continuous at `0` and at
`Δ⊥`, then `|H(x, 0, -‖Δ⊥‖²) - H(x, 0, 0)| ≤ 2π² ‖Δ⊥‖² ∫ d²b ‖b‖² |q(x, b)|`. The constant is
independent of `Δ⊥`, so of `t = -‖Δ⊥‖²`; integrated over the momentum fraction it is the
dominating function that lets the slope of `hasDerivWithinAt_gpd_zero_skewness` pass under an
integral over `x`. -/
theorem abs_gpd_zero_skewness_sub_le
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b) {Δ : Transverse}
    (hΔ : ContinuousAt (zeroSkewnessProfile H i x) Δ)
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    |H i x 0 (-‖Δ‖ ^ 2) - H i x 0 0| ≤
      2 * π ^ 2 * ‖Δ‖ ^ 2 * ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b| := by
  have hFint := integrable_impactParameterTransform_of_integrable_norm_sq_mul hmom
  have hg : Integrable fun b => ‖b‖ ^ 2 * |impactParameterTransform H i x b| :=
    hmom.abs.congr (ae_of_all _ fun b => by simp only [abs_mul, abs_pow, abs_norm])
  calc |H i x 0 (-‖Δ‖ ^ 2) - H i x 0 0|
      = ‖∫ b, (1 - cos (2 * π * ⟪b, Δ⟫_ℝ)) * impactParameterTransform H i x b‖ := by
        rw [abs_sub_comm, integral_one_sub_cos_mul_impactParameterTransform hint hFint hΔ h0,
          Real.norm_eq_abs]
    _ ≤ ∫ b, 2 * π ^ 2 * ‖Δ‖ ^ 2 * (‖b‖ ^ 2 * |impactParameterTransform H i x b|) :=
        norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ fun b => ?_)
    _ = 2 * π ^ 2 * ‖Δ‖ ^ 2 * ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b| :=
        integral_const_mul _ _
  -- `1 - cos u ≤ u² / 2` with `u = 2π ⟪b, Δ⟫`, and `⟪b, Δ⟫² ≤ ‖b‖² ‖Δ‖²`.
  have hin : ⟪b, Δ⟫_ℝ ^ 2 ≤ (‖b‖ * ‖Δ‖) ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b Δ) 2
  have hu : 1 - cos (2 * π * ⟪b, Δ⟫_ℝ) ≤ 2 * π ^ 2 * ‖Δ‖ ^ 2 * ‖b‖ ^ 2 := by
    have h := one_sub_sq_div_two_le_cos (x := 2 * π * ⟪b, Δ⟫_ℝ)
    nlinarith [sq_nonneg π]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (cos_le_one _))]
  linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (impactParameterTransform H i x b))]

/-- **The Lipschitz bound in `t`.** Under the hypotheses of `abs_gpd_zero_skewness_sub_le` at
`Δ⊥ = √(-t) eⱼ`, for `t ≤ 0`,
`|H(x, 0, t) - H(x, 0, 0)| ≤ 2π² (-t) ∫ d²b ‖b‖² |q(x, b)|`. -/
theorem abs_gpd_zero_skewness_sub_le_of_nonpos
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hmom : Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b) {t : ℝ} (ht : t ≤ 0)
    (j : Fin 2)
    (hΔ : ContinuousAt (zeroSkewnessProfile H i x) (√(-t) • EuclideanSpace.single j (1 : ℝ)))
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    |H i x 0 t - H i x 0 0| ≤
      2 * π ^ 2 * (-t) * ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b| := by
  have h := abs_gpd_zero_skewness_sub_le hint hmom hΔ h0
  rwa [norm_sqrt_neg_smul_single_sq ht, neg_neg] at h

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
  have h₁ := hasDerivWithinAt_gpd_zero_skewness (integrable_zeroSkewnessProfile_of_exp hB hH)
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
theorem transverseRadiusSq_of_exp (hq : q ≠ 0) (hB : 0 < B)
    (hH : ∀ t ≤ 0, H i x 0 t = q * exp (B * t)) :
    transverseRadiusSq H i x = 4 * B := by
  rw [transverseRadiusSq_def, impactParameterSecondMoment_of_exp hB hH,
    integral_impactParameterTransform_of_exp hB hH]
  field_simp
  ring

end GPD
end Parton
end Particles
end EpsilonEridani
