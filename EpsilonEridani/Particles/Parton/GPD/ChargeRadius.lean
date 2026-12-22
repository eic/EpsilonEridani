/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic
public import EpsilonEridani.Particles.Parton.GPD.Moments
public import EpsilonEridani.Particles.Parton.GPD.TransverseRadius
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricIntegralExtensions

/-!
# The charge radius from the transverse radii of a GPD

The charge-weighted zeroth moment of the zero-skewness distributions,

`F(t) = ∑ᵢ eᵢ ∫_{-1}^{1} dx Hᵢ(x, 0, t)`,

is a function of the momentum transfer whose slope at `t = 0` gives the squared radius
`chargeRadiusSq F = 6 dF/dt (0)` (`Particles.Hadron.ElectromagneticFormFactor.chargeRadiusSq`).
For the nucleon, with `eᵢ` the quark charges, the zeroth-moment sum rule identifies `F` with the
Dirac form factor `F₁`, so this is the Dirac radius; the Sachs electric radius adds the Foldy term
(`Particles.Hadron.ElectromagneticFormFactor.chargeRadiusSq_sachsElectric`). That sum rule is
neither proved nor used here: the theorems below are about the function `F` itself, for any
weights `eᵢ`.

At fixed momentum fraction the slope of `t ↦ Hᵢ(x, 0, t)` is `π²` times the second moment of
the impact-parameter transform `qᵢ(x, b)`. Integrating over `x` and summing with the weights
gives, under the hypotheses below and with no assumption that `Hᵢ(x, 0, 0) ≠ 0`,

`chargeRadiusSq F = (3 / 2) ∑ᵢ eᵢ ∫_{-1}^{1} dx (2π)² ∫ d²b ‖b‖² qᵢ(x, b)`.

When `Hᵢ(x, 0, 0) ≠ 0`, the second moment is `Hᵢ(x, 0, 0) ⟨b⊥²⟩ᵢ(x) / (4π²)` with `⟨b⊥²⟩ᵢ(x)`
the mean squared transverse radius (`EpsilonEridani.Particles.Parton.GPD.TransverseRadius`); where
`Hᵢ(x, 0, 0) = 0` the radius is `0` by convention while the second moment need not be. So, when
`Hᵢ(x, 0, 0) ≠ 0` for almost every `x`, the special case relates the two notions of size:

`chargeRadiusSq F = (3 / 2) ∑ᵢ eᵢ ∫_{-1}^{1} dx Hᵢ(x, 0, 0) ⟨b⊥²⟩ᵢ(x)`.

The factor `3 / 2` converts a two-dimensional mean square into a three-dimensional one: the
radius `chargeRadiusSq` is `6` times the slope, the transverse radius `4` times the logarithmic
slope. For the exponential profile `Hᵢ(x, 0, t) = qᵢ(x) e^{B t}` both sides are `6 B ∑ᵢ eᵢ ∫ qᵢ`.

## Main results

* `hasDerivWithinAt_mellinMomentGpd_zero_zero_skewness`: the zeroth moment
  `t ↦ ∫ dx H(x, 0, t)` has slope `π² ∫ dx ∫ d²b ‖b‖² q(x, b)` at `t = 0` within `t ≤ 0`.
  `derivWithin_mellinMomentGpd_zero_zero_skewness` is its `derivWithin` form.
* `chargeRadiusSq_sum_mul_mellinMomentGpd`: the squared charge radius of the weighted zeroth
  moment is `3 / 2` times the weighted `x`-integral of the second moments in the physical impact
  parameter.
* `chargeRadiusSq_sum_mul_mellinMomentGpd_eq_transverseRadiusSq`: the same with the second
  moment written as `H(x, 0, 0) ⟨b⊥²⟩(x)`, when `H(x, 0, 0) ≠ 0` for almost every `x`.
* `chargeRadiusSq_sum_mul_mellinMomentGpd_of_exp`: for the exponential profile
  `Hᵢ(x, 0, t) = qᵢ(x) e^{B t}` the hypotheses hold and the radius is `6 B ∑ᵢ eᵢ ∫ dx qᵢ(x)`.

## Hypotheses

Beyond the hypotheses of `hasDerivWithinAt_gpd_zero_skewness` for almost every `x` (with the
profile continuous on the whole transverse plane), the slope passes under the `x`-integral when
the absolute second moment `x ↦ ∫ d²b ‖b‖² |q(x, b)|` is integrable on `[-1, 1]`: by
`abs_gpd_zero_skewness_sub_le` the difference quotient `|H(x, 0, t) - H(x, 0, 0)| / |t|` is at most
`2π² ∫ d²b ‖b‖² |q(x, b)|`, a bound independent of `t`, and integrating that bound over
`x ∈ [-1, 1]` gives the dominating function for differentiating under the `x`-integral. The
identity in terms of `⟨b⊥²⟩ᵢ(x)` further needs `Hᵢ(x, 0, 0) ≠ 0` for almost every `x`.
The forward values `x ↦ H(x, 0, 0)` are assumed integrable and `x ↦ H(x, 0, t)` measurable.

## References

* M. Burkardt, *Impact parameter space interpretation for generalized parton distributions*,
  Int. J. Mod. Phys. A **18** (2003) 173 (arXiv:hep-ph/0207047), §2.
* G. A. Miller, *Transverse charge densities*, Ann. Rev. Nucl. Part. Sci. **60** (2010) 1
  (arXiv:1002.0355).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GPD

open GTMD (Transverse)
open Hadron.ElectromagneticFormFactor (chargeRadiusSq chargeRadiusSq_eq)

variable {Flavor : Type} {H : Gpd Flavor} {i : Flavor}

/-- **The slope of the zeroth moment.** Suppose that for almost every `x ∈ [-1, 1]` the
zero-skewness profile is integrable and continuous and its impact-parameter transform has a finite
second moment, that the absolute second moment `x ↦ ∫ d²b ‖b‖² |q(x, b)|` and the forward value
`x ↦ H(x, 0, 0)` are integrable on `[-1, 1]`, and that `x ↦ H(x, 0, t)` is a.e.-strongly
measurable for `t < 0`. Then the zeroth moment `t ↦ ∫ dx H(x, 0, t)` has derivative
`π² ∫ dx ∫ d²b ‖b‖² q(x, b)` at `t = 0` within `t ≤ 0`. -/
theorem hasDerivWithinAt_mellinMomentGpd_zero_zero_skewness
    (hint : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), Integrable (zeroSkewnessProfile H i x))
    (hmom : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), Continuous (zeroSkewnessProfile H i x))
    (hmeas : ∀ t < 0, AEStronglyMeasurable (fun x => H i x 0 t) (volume.restrict (Icc (-1) 1)))
    (hH0 : IntegrableOn (fun x => H i x 0 0) (Icc (-1) 1))
    (hbound : IntegrableOn (fun x => ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b|)
      (Icc (-1) 1)) :
    HasDerivWithinAt (mellinMomentGpd H 0 i 0)
      (π ^ 2 * ∫ x in Icc (-1) 1, impactParameterSecondMoment H i x) (Iic 0) 0 := by
  have hM : mellinMomentGpd H 0 i 0 = fun t => ∫ x in Icc (-1) 1, H i x 0 t := by
    ext t
    simp only [mellinMomentGpd_eq_integral, pow_zero, one_mul]
  rw [hM, ← integral_const_mul]
  refine hasDerivWithinAt_integral_of_dominated_loc_of_lip
    (bound := fun x => 2 * π ^ 2 * ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b|)
    ?_ hH0 ?_ (hbound.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
    rcases ht.lt_or_eq with ht | rfl
    · exact hmeas t ht
    · exact hH0.aestronglyMeasurable
  · -- The bound `abs_gpd_zero_skewness_sub_le` at `Δ⊥ = √(-t) e₀`, where `-‖Δ⊥‖² = t`.
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
    filter_upwards [hint, hmom, hcont] with x hi hm hc
    have hn : ‖√(-t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = -t := by
      simp [norm_smul, sq_sqrt (neg_nonneg.2 ht)]
    have h := abs_gpd_zero_skewness_sub_le hi hm hc.continuousAt hc.continuousAt
      (Δ := √(-t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [hn, neg_neg] at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonpos ht]
    linarith
  · filter_upwards [hint, hmom, hcont] with x hi hm hc
    exact hasDerivWithinAt_gpd_zero_skewness hi hm (Eventually.of_forall fun _ => hc.continuousAt)

/-- The slope of the zeroth moment `t ↦ ∫ dx H(x, 0, t)` at `t = 0`, as a `derivWithin` on the
spacelike half-line, under the hypotheses of
`hasDerivWithinAt_mellinMomentGpd_zero_zero_skewness`. -/
theorem derivWithin_mellinMomentGpd_zero_zero_skewness
    (hint : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), Integrable (zeroSkewnessProfile H i x))
    (hmom : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), Continuous (zeroSkewnessProfile H i x))
    (hmeas : ∀ t < 0, AEStronglyMeasurable (fun x => H i x 0 t) (volume.restrict (Icc (-1) 1)))
    (hH0 : IntegrableOn (fun x => H i x 0 0) (Icc (-1) 1))
    (hbound : IntegrableOn (fun x => ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b|)
      (Icc (-1) 1)) :
    derivWithin (mellinMomentGpd H 0 i 0) (Iic 0) 0 =
      π ^ 2 * ∫ x in Icc (-1) 1, impactParameterSecondMoment H i x :=
  (hasDerivWithinAt_mellinMomentGpd_zero_zero_skewness hint hmom hcont hmeas hH0
    hbound).derivWithin (uniqueDiffWithinAt_Iic 0)

variable (s : Finset Flavor) (e : Flavor → ℝ)

/-- **The charge radius from the transverse second moments.** Under the hypotheses of
`hasDerivWithinAt_mellinMomentGpd_zero_zero_skewness` for each flavour in `s`, the squared charge
radius of the weighted zeroth moment `F(t) = ∑ᵢ eᵢ ∫ dx Hᵢ(x, 0, t)` is `3 / 2` times the weighted
`x`-integral of the second moments `(2π)² ∫ d²b ‖b‖² qᵢ(x, b)` in the physical impact
parameter. -/
theorem chargeRadiusSq_sum_mul_mellinMomentGpd
    (hint : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable (zeroSkewnessProfile H i x))
    (hmom : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Continuous (zeroSkewnessProfile H i x))
    (hmeas : ∀ i ∈ s, ∀ t < 0,
      AEStronglyMeasurable (fun x => H i x 0 t) (volume.restrict (Icc (-1) 1)))
    (hH0 : ∀ i ∈ s, IntegrableOn (fun x => H i x 0 0) (Icc (-1) 1))
    (hbound : ∀ i ∈ s,
      IntegrableOn (fun x => ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b|) (Icc (-1) 1)) :
    chargeRadiusSq (fun t => ∑ i ∈ s, e i * mellinMomentGpd H 0 i 0 t) =
      3 / 2 * ∑ i ∈ s, e i *
        ∫ x in Icc (-1) 1, (2 * π) ^ 2 * impactParameterSecondMoment H i x := by
  have h := HasDerivWithinAt.fun_sum fun i hi =>
    (hasDerivWithinAt_mellinMomentGpd_zero_zero_skewness (hint i hi) (hmom i hi) (hcont i hi)
      (hmeas i hi) (hH0 i hi) (hbound i hi)).const_mul (e i)
  rw [chargeRadiusSq_eq h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  ring

/-- **The charge radius is the weighted integral of the transverse radii.** Under the hypotheses
of `chargeRadiusSq_sum_mul_mellinMomentGpd`, if moreover `Hᵢ(x, 0, 0) ≠ 0` for almost every
`x ∈ [-1, 1]` and each flavour in `s`, the squared charge radius of the weighted zeroth moment
`F(t) = ∑ᵢ eᵢ ∫ dx Hᵢ(x, 0, t)` is
`chargeRadiusSq F = (3 / 2) ∑ᵢ eᵢ ∫ dx Hᵢ(x, 0, 0) ⟨b⊥²⟩ᵢ(x)`. -/
theorem chargeRadiusSq_sum_mul_mellinMomentGpd_eq_transverseRadiusSq
    (hint : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable (zeroSkewnessProfile H i x))
    (hmom : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable fun b => ‖b‖ ^ 2 * impactParameterTransform H i x b)
    (hcont : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Continuous (zeroSkewnessProfile H i x))
    (hmeas : ∀ i ∈ s, ∀ t < 0,
      AEStronglyMeasurable (fun x => H i x 0 t) (volume.restrict (Icc (-1) 1)))
    (hH0 : ∀ i ∈ s, IntegrableOn (fun x => H i x 0 0) (Icc (-1) 1))
    (hbound : ∀ i ∈ s,
      IntegrableOn (fun x => ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b|) (Icc (-1) 1))
    (hfwd : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), H i x 0 0 ≠ 0) :
    chargeRadiusSq (fun t => ∑ i ∈ s, e i * mellinMomentGpd H 0 i 0 t) =
      3 / 2 * ∑ i ∈ s, e i * ∫ x in Icc (-1) 1, H i x 0 0 * transverseRadiusSq H i x := by
  rw [chargeRadiusSq_sum_mul_mellinMomentGpd s e hint hmom hcont hmeas hH0 hbound]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => congrArg _ (integral_congr_ae ?_))
  filter_upwards [hint i hi, hmom i hi, hcont i hi, hfwd i hi] with x hi hm hc h0
  rw [transverseRadiusSq_eq_div_forward hi
    (integrable_impactParameterTransform_of_integrable_norm_sq_mul hm) hc.continuousAt]
  field_simp

/-! ### The exponential `t`-profile -/

/-- **The exponential `t`-profile.** If `Hᵢ(x, 0, t) = qᵢ(x) e^{B t}` for `x ∈ [-1, 1]` and
`t ≤ 0`, with slope `B > 0` and each `qᵢ` integrable on `[-1, 1]`, then the hypotheses of
`chargeRadiusSq_sum_mul_mellinMomentGpd` hold and the squared charge radius of the weighted zeroth
moment is `6 B ∑ᵢ eᵢ ∫ dx qᵢ(x)`: `3 / 2` times the transverse radius `4 B` of every momentum
fraction, weighted by the forward values. -/
theorem chargeRadiusSq_sum_mul_mellinMomentGpd_of_exp {q : Flavor → ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hq : ∀ i ∈ s, IntegrableOn (q i) (Icc (-1) 1))
    (hH : ∀ i ∈ s, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ≤ 0, H i x 0 t = q i x * exp (B * t)) :
    chargeRadiusSq (fun t => ∑ i ∈ s, e i * mellinMomentGpd H 0 i 0 t) =
      6 * B * ∑ i ∈ s, e i * ∫ x in Icc (-1) 1, q i x := by
  have hae (i) (hi : i ∈ s) : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      ∀ t ≤ 0, H i x 0 t = q i x * exp (B * t) :=
    ae_restrict_of_forall_mem measurableSet_Icc (hH i hi)
  -- The absolute second moment is `|qᵢ(x)|` times that of the unit Gaussian transform.
  have hbound (i) (hi : i ∈ s) :
      IntegrableOn (fun x => ∫ b, ‖b‖ ^ 2 * |impactParameterTransform H i x b|) (Icc (-1) 1) := by
    refine IntegrableOn.congr_fun ((hq i hi).norm.mul_const
      (∫ b : Transverse, ‖b‖ ^ 2 * (π / B * exp (-(π ^ 2 * ‖b‖ ^ 2 / B)))))
      (fun x hx => ?_) measurableSet_Icc
    simp only [impactParameterTransform_eq_of_exp hB (hH i hi x hx), ← integral_const_mul,
      Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos pi_pos hB), abs_of_pos (exp_pos _)]
    exact integral_congr_ae (ae_of_all _ fun b => by ring)
  rw [chargeRadiusSq_sum_mul_mellinMomentGpd s e
    (fun i hi => (hae i hi).mono fun x hx => integrable_zeroSkewnessProfile_of_exp hB hx)
    (fun i hi => (hae i hi).mono fun x hx =>
      integrable_norm_sq_mul_impactParameterTransform_of_exp hB hx)
    (fun i hi => (hae i hi).mono fun x hx => continuous_zeroSkewnessProfile_of_exp hx)
    (fun i hi t ht => ((hq i hi).1.mul_const (exp (B * t))).congr
      ((hae i hi).mono fun x hx => (hx t ht.le).symm))
    (fun i hi => (hq i hi).congr_fun (fun x hx => by simp [hH i hi x hx 0 le_rfl])
      measurableSet_Icc)
    hbound, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  -- At each `x` the second moment is `qᵢ(x) B / π²`.
  rw [setIntegral_congr_fun measurableSet_Icc fun x hx => by
    rw [impactParameterSecondMoment_of_exp hB (hH i hi x hx)], integral_const_mul,
    integral_div, integral_mul_const]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

end GPD
end Parton
end Particles
end EpsilonEridani
