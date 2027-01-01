/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Gluon.Basic
public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Inversion

/-!
# Transverse-momentum reduction of the gluon GTMD

At nonzero momentum fraction, transverse Fourier inversion relates the transverse momentum
integral of the regular gluon GTMD to the straight-link gluon correlator with both field-strength
indices open. Both profiles and the transverse momentum slice must be integrable. At nonzero
average plus momentum, zero transverse separation must be a Lebesgue point of the longitudinal
transform.
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector LightFront Matrix

variable {c H G : Type*} [Fintype c] [DecidableEq c] [AddCommGroup H] [Module ℂ H] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* unitaryGroup c ℂ)
  (F : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

local notation "P⁺" => plusComponent ((2⁻¹ : ℝ) • (p + p'))

/-- The `x`-weighted transverse gluon GTMD integral recovers the straight-link gluon correlator.
Assume `x ≠ 0` and integrability of both profiles and the transverse momentum slice. At nonzero
average plus momentum, zero transverse separation must be a Lebesgue point of the longitudinal
Fourier integral. At zero average plus momentum, both sides vanish by total division. -/
theorem regularGluonCorrelator_eq_mul_integral_gtmdRegularGluonCorrelator
    (L : GluonLinkTopology) (Λ : ℝ) (i j : Fin 2) {x : ℝ}
    (hx : x ≠ 0)
    (h : Integrable (GPD.gluonLightConeProfile W ρ F v u i j))
    (hGTMD : Integrable (gluonLightFrontProfile W ρ F L Λ v u i j))
    (hTransverse : Integrable (regularGluonCorrelator W ρ F L Λ v u i j hGTMD x))
    (hLebesgue : P⁺ ≠ 0 → IsLebesguePoint volume
      (lightFrontLongitudinalFourier (x * P⁺) (gluonLightFrontProfile W ρ F L Λ v u i j)) 0) :
    GPD.regularGluonCorrelator W ρ F v u i j h x =
      (x : ℂ) * ∫ kT, regularGluonCorrelator W ρ F L Λ v u i j hGTMD x kT := by
  rcases eq_or_ne P⁺ 0 with hP | hP
  · rw [GPD.regularGluonCorrelator_eq_zero_of_plusComponent_eq_zero W ρ F v u h x hP]
    have hZero : (fun kT => regularGluonCorrelator W ρ F L Λ v u i j hGTMD x kT) = 0 :=
      funext fun kT => regularGluonCorrelator_eq_zero_of_mul_plusComponent_eq_zero
        W ρ F L Λ v u i j hGTMD x kT (by rw [hP, mul_zero])
    rw [hZero, integral_zero', mul_zero]
  have hNorm : (↑(4 * Real.pi ^ 3 * (x * P⁺) : ℝ) : ℂ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero)) (mul_ne_zero hx hP)))
  have hFourier : Integrable (lightFrontFourier (x * P⁺) ·
      (gluonLightFrontProfile W ρ F L Λ v u i j)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hNorm) _).mp (by
      rwa [← funext (regularGluonCorrelator_def W ρ F L Λ v u i j hGTMD x)])
  simp only [GPD.regularGluonCorrelator_eq_integral, regularGluonCorrelator_def,
    integral_const_mul, integral_lightFrontFourier _ hGTMD hFourier (hLebesgue hP),
    finrank_euclideanSpace_fin,
    lightFrontLongitudinalFourier_eq_integral, gluonLightFrontProfile_mk_zero,
    Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  generalize (∫ s : ℝ, Complex.exp (↑(x * P⁺ * s) * Complex.I) *
    GPD.gluonLightConeProfile W ρ F v u i j s) = amplitude
  push_cast
  field_simp [Real.pi_ne_zero, hx, hP]
  ring

end EpsilonEridani.Particles.Parton.GTMD
