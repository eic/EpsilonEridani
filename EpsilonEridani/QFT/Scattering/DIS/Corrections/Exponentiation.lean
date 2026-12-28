/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.MultiPhoton
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.ChargedLine

/-!
# Exponentiation of soft photons for a charged line

A particle of charge `Q` scatters from momentum `p` to `p'`. The virtual soft correction `V` and
the soft-real correction `S` of this charged line each contain the logarithm of the photon mass `λ`,
and the logarithms cancel in `V + S`. This file sums the emission of any number of real photons,
each with energy below `ω₀`. The rate for `n` photons is `Sⁿ / n!`, so together with the exponential
`exp V` of the virtual correction the sum is a factor `exp (V + S)` of the form found by Yennie,
Frautschi and Suura.

The real part `S` is `2α` times their real infrared function. The virtual part `V` is not `2α` times
their virtual infrared function `B`: `V` takes the numerators of the leg propagators at zero photon
momentum, while `B` keeps the photon momentum in them. The two have the same logarithm of the photon
mass and differ by an infrared-finite function of the momenta. The infrared-finite residual that
multiplies the factor must therefore be defined relative to this `V`, and it is not the residual of
Yennie, Frautschi and Suura.

The infrared cancellation at first order then gives the cancellation to all orders: the factor has a
finite positive limit as `λ → 0`, which depends on the cutoff as a power of `ω₀`. Multiplied by
`exp V`, the rate for any fixed number of photons vanishes in the same limit, if the particle
changes its velocity. This is the observation of Bloch and Nordsieck that scattering is always
accompanied by infinitely many soft photons.

The factor `Sⁿ / n!` is derived from the sum of emission diagrams, in
`EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.MultiPhoton`. That the virtual photons
exponentiate is part of the definition of `yfsFactor` and is not derived here.

## Main definitions

* `yfsFactor α Q p p' lam ω₀`: the exponentiated soft factor of a charged line.

## Main statements

* `hasSum_exp_mul_softEmissionRate`: the sum over the number of real photons.
* `rescale_exp_mul_mk_softEmissionRate`: the same as an identity of power series in `α`.
* `hasSum_pow_mul_coeff_yfsFactor`: that power series sums to `yfsFactor`.
* `tendsto_yfsFactor`: the photon mass can be removed.
* `tendsto_exp_mul_softEmissionRate_nhdsGT_zero`: with the virtual factor `exp V` included, the rate
  for a fixed number of photons vanishes.

## References

* F. Bloch and A. Nordsieck, *Note on the radiation field of the electron*, Phys. Rev. **52**
  (1937) 54.
* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. **13** (1961) 379.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open DIS.Kinematics Lorentz.Vector Set Filter
open scoped Topology Lorentz.Vector Nat

/-- The exponentiated soft factor of a charged line `p → p'` of charge `Q`, for a photon mass `lam`
and real photons of energy at most `ω₀`. It is the exponential of the first-order virtual correction
with numerators at zero photon momentum (`chargedLineSoftVirtualCorrection`) plus the first-order
soft-real correction. This is the form of Yennie, Frautschi and Suura. Their virtual infrared
function keeps the photon momentum in the numerators, so their factor differs from this one by an
infrared-finite function of the momenta. -/
def yfsFactor (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) : ℝ :=
  Real.exp (chargedLineSoftVirtualCorrection α Q p p' lam +
    eikonalSoftRealContraction α (chargedLine p p' Q) (chargedLine p p' Q) lam ω₀)

lemma yfsFactor_def (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    yfsFactor α Q p p' lam ω₀ = Real.exp (chargedLineSoftVirtualCorrection α Q p p' lam +
      eikonalSoftRealContraction α (chargedLine p p' Q) (chargedLine p p' Q) lam ω₀) := (rfl)

lemma yfsFactor_pos (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    0 < yfsFactor α Q p p' lam ω₀ :=
  Real.exp_pos _

/-- Without momentum transfer the exponentiated soft factor is one. -/
@[simp] theorem yfsFactor_self (α Q : ℝ) (p : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    yfsFactor α Q p p lam ω₀ = 1 := by
  simp [yfsFactor_def]

/-- Exchanging the incoming and outgoing momenta preserves the exponentiated soft factor. -/
theorem yfsFactor_comm (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    yfsFactor α Q p p' lam ω₀ = yfsFactor α Q p' p lam ω₀ := by
  rw [yfsFactor_def, yfsFactor_def, chargedLineSoftVirtualCorrection_comm,
    eikonalSoftRealContraction_chargedLine_comm]

/-- The dependence of the exponentiated soft factor on the fine-structure constant: the exponent is
`α` times its value at `α = 1`. -/
theorem yfsFactor_eq_exp_mul (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    yfsFactor α Q p p' lam ω₀ = Real.exp (α * (chargedLineSoftVirtualCorrection 1 Q p p' lam +
      eikonalSoftRealContraction 1 (chargedLine p p' Q) (chargedLine p p' Q) lam ω₀)) := by
  rw [yfsFactor_def, chargedLineSoftVirtualCorrection_eq_mul, eikonalSoftRealContraction_eq_mul,
    mul_add]

open PowerSeries in
/-- The expansion of the exponentiated soft factor in the fine-structure constant. The coefficients
are those of the power series in `rescale_exp_mul_mk_softEmissionRate`. -/
theorem hasSum_pow_mul_coeff_yfsFactor (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    HasSum (fun n => α ^ n * coeff n (rescale (chargedLineSoftVirtualCorrection 1 Q p p' lam +
      eikonalSoftRealContraction 1 (chargedLine p p' Q) (chargedLine p p' Q) lam ω₀)
        (PowerSeries.exp ℝ))) (yfsFactor α Q p p' lam ω₀) := by
  rw [yfsFactor_eq_exp_mul, Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun n => ?_
  simp [mul_pow, div_eq_mul_inv, mul_assoc]

variable {p p' : Lorentz.Vector 3}

/-- **Exponentiation of soft emission.** The rates for the emission of `n` real soft photons, each
multiplied by the exponentiated virtual correction, sum to the exponentiated soft factor. The
virtual correction has its numerators at zero photon momentum, as described at `yfsFactor`. -/
theorem hasSum_exp_mul_softEmissionRate (α Q : ℝ)
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    HasSum (fun n => Real.exp (chargedLineSoftVirtualCorrection α Q p p' lam) *
      softEmissionRate α (chargedLine p p' Q) n lam ω₀) (yfsFactor α Q p p' lam ω₀) := by
  rw [yfsFactor_def, Real.exp_add]
  exact (hasSum_softEmissionRate α _
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' Q) hlam hcut).mul_left _

open PowerSeries in
/-- Exponentiation order by order in the fine-structure constant, as an identity of formal power
series in `α`. The virtual and the soft-real correction are linear in `α`
(`chargedLineSoftVirtualCorrection_eq_mul`, `eikonalSoftRealContraction_eq_mul`), and the rate for
`n` photons is homogeneous of degree `n` (`softEmissionRate_eq_pow_mul`), so the coefficients are
the values at `α = 1`. The right-hand side sums to `yfsFactor` at every value of `α`
(`hasSum_pow_mul_coeff_yfsFactor`). -/
theorem rescale_exp_mul_mk_softEmissionRate (Q : ℝ)
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    let L := chargedLine p p' Q
    rescale (chargedLineSoftVirtualCorrection 1 Q p p' lam) (PowerSeries.exp ℝ) *
        PowerSeries.mk (fun n => softEmissionRate 1 L n lam ω₀) =
      rescale (chargedLineSoftVirtualCorrection 1 Q p p' lam +
        eikonalSoftRealContraction 1 L L lam ω₀) (PowerSeries.exp ℝ) := by
  intro L
  rw [mk_softEmissionRate_eq_rescale_exp L
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' Q) hlam hcut, exp_mul_exp_eq_exp_add]

/-- **Infrared finiteness to all orders.** For future timelike momenta the exponentiated soft factor
has a finite, nonzero limit as the photon mass is removed. It depends on the cutoff as `ω₀ ^ β`,
where `β = (α / π) A(1)` is the coefficient of the infrared logarithm. -/
theorem tendsto_yfsFactor (α Q : ℝ)
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    let A := eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q)
    Tendsto (fun lam => yfsFactor α Q p p' lam ω₀) (𝓝[>] 0)
      (𝓝 (Real.exp (chargedLineSoftVirtualFinitePart α Q p p' +
        α / Real.pi * softRadialRemainder A) * ω₀ ^ (α / Real.pi * A 1))) := by
  intro A
  have h := (Real.continuous_exp.tendsto _).comp
    (tendsto_chargedLineSoftVirtualCorrection_add_eikonalSoftRealContraction α Q hp hp' hω)
  rw [Real.rpow_def_of_pos hω, ← Real.exp_add]
  convert h.congr fun lam => (yfsFactor_def α Q p p' lam ω₀).symm using 3
  ring

/-- **Bloch–Nordsieck.** If a charged particle changes its velocity, the rate for the emission of
any fixed number of soft photons, with the virtual corrections included, vanishes as the photon mass
is removed. For `n = 0` this is the rate for scattering without radiation. -/
theorem tendsto_exp_mul_softEmissionRate_nhdsGT_zero {α Q : ℝ} (hα : 0 < α) (hQ : Q ≠ 0)
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) (n : ℕ) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => Real.exp (chargedLineSoftVirtualCorrection α Q p p' lam) *
      softEmissionRate α (chargedLine p p' Q) n lam ω₀) (𝓝[>] 0) (𝓝 0) := by
  have hS := tendsto_eikonalSoftRealContraction_chargedLine_nhdsGT_zero_atTop hα hQ hp hp' hrel hω
  have hmain := ((tendsto_yfsFactor α Q hp hp' hω).mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hS)).div_const (n ! : ℝ)
  rw [mul_zero, zero_div] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hω] with lam hlam
  rw [softEmissionRate_eq_pow_div_factorial α _
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' Q) _ hlam.1 hlam.2, yfsFactor_def,
    Function.comp_apply, Real.exp_add, Real.exp_neg]
  field_simp

end EpsilonEridani.QFT.Scattering.DIS.Corrections
