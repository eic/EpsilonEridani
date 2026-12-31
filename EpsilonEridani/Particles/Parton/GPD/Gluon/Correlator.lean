/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Gluon.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions
import EpsilonEridani.Particles.Parton.GTMD.Correlator.Fourier

/-!
# Straight-link gluon light-cone correlator

In a light-front frame, the off-forward field-strength bilocal has two open transverse indices.
The outgoing and incoming components are joined by straight Wilson lines in the colour trace.
The field-amplitude model is the same one used by `GTMD.gluonBilocal`, with `F^{+i}` supplied as
linear maps from target states to colour matrices. The gauge transformation acts on both fields
and on the endpoint links.

The open indices retain the trace, antisymmetric and symmetric traceless channels for separate
helicity decompositions. The trace normalization is that of an `x`-weighted density.
The transverse integral of the existing gluon GTMD, multiplied by `x`, recovers this correlator
at nonzero `x` when the partial Fourier inversion is valid. Both staple topologies reduce to
the same straight-link operator at zero transverse separation.

## References

* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark and gluon
  for a spin-1/2 target*, JHEP 09 (2013) 138, [arXiv:1307.4497](https://arxiv.org/abs/1307.4497),
  equation (2.5), for the open-index gluon operator and GTMD normalization.
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2, for the convention
  in which the forward gluon distribution is `x g(x)`.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector LightFront Matrix
open scoped ComplexConjugate Matrix

variable {c H G : Type*} [Fintype c] [DecidableEq c] [AddCommGroup H] [Module ℂ H] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* unitaryGroup c ℂ)
  (F : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

local notation "P⁺" => plusComponent ((2⁻¹ : ℝ) • (p + p'))

/-- The straight-link `F^{+i} F^{+j}` profile at minus-coordinate separation `s`,
between outgoing state `v` and incoming state `u`. The two fundamental links act by
conjugation on the incoming colour matrix. -/
def gluonLightConeProfile (i j : Fin 2) (s : ℝ) : ℂ :=
  let a := ofLightFront 0 (-(s / 2)) 0
  let b := ofLightFront 0 (s / 2) 0
  trace ((F a i v.val)ᴴ * (ρ (W a b) : Matrix c c ℂ) * F b j u.val *
    (ρ (W b a) : Matrix c c ℂ))

theorem gluonLightConeProfile_def (i j : Fin 2) (s : ℝ) :
    gluonLightConeProfile W ρ F v u i j s =
      let a := ofLightFront 0 (-(s / 2)) 0
      let b := ofLightFront 0 (s / 2) 0
      trace ((F a i v.val)ᴴ * (ρ (W a b) : Matrix c c ℂ) * F b j u.val *
        (ρ (W b a) : Matrix c c ℂ)) := (rfl)

/-- At zero transverse separation, the gluon GTMD profile restricts to the straight-link profile
for either staple topology and any cutoff. -/
@[simp]
theorem _root_.EpsilonEridani.Particles.Parton.GTMD.gluonLightFrontProfile_mk_zero
    (L : GTMD.GluonLinkTopology) (Λ : ℝ) (i j : Fin 2) (s : ℝ) :
    GTMD.gluonLightFrontProfile W ρ F L Λ v u i j (s, 0) =
      gluonLightConeProfile W ρ F v u i j s := by
  simpa only [GTMD.gluonLightFrontProfile_def, _root_.smul_zero, neg_zero,
    gluonLightConeProfile_def] using
    GTMD.gluonBilocal_of_sub_mem_span_singleton W ρ F L
      (ofLightFront_sub_mem_span_singleton (-(s / 2)) (s / 2)) Λ i j v.val u.val

/-- Gauge covariance of the fields and of the straight links gives gauge invariance of the
contracted colour trace. -/
@[simp]
theorem gluonLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (i j : Fin 2) (s : ℝ) :
    gluonLightConeProfile (Ω • W) ρ
      (fun a i => (Unitary.conjStarAlgAut ℂ _ (ρ (Ω a))).toAlgEquiv.toLinearMap.comp (F a i))
      v u i j s = gluonLightConeProfile W ρ F v u i j s := by
  simpa only [GTMD.gluonLightFrontProfile_mk_zero] using
    GTMD.gluonLightFrontProfile_gaugeLink_smul W ρ F (.weizsaeckerWilliams true) 0 v u Ω i j (s, 0)

/-- Gauge transformations of the link and the fields preserve profile integrability. -/
@[simp]
theorem integrable_gluonLightConeProfile_gaugeLink_smul_iff
    (Ω : Lorentz.Vector → G) (i j : Fin 2) :
    Integrable (gluonLightConeProfile (Ω • W) ρ
      (fun a i => (Unitary.conjStarAlgAut ℂ _ (ρ (Ω a))).toAlgEquiv.toLinearMap.comp (F a i))
      v u i j) ↔ Integrable (gluonLightConeProfile W ρ F v u i j) := by
  rw [funext (gluonLightConeProfile_gaugeLink_smul W ρ F v u Ω i j)]

/-- Exchanging the external states and transposing the transverse indices conjugates
the profile at the reversed separation. -/
theorem gluonLightConeProfile_swap (i j : Fin 2) (s : ℝ) :
    gluonLightConeProfile W ρ F u v j i s = conj (gluonLightConeProfile W ρ F v u i j (-s)) := by
  simpa only [Prod.neg_mk, neg_zero, GTMD.gluonLightFrontProfile_mk_zero] using
    GTMD.gluonLightFrontProfile_swap W ρ F (.weizsaeckerWilliams true) 0 v u i j (s, 0)

/-- Swapping the external states and transposing the indices preserves profile integrability. -/
theorem integrable_gluonLightConeProfile_swap {i j : Fin 2}
    (h : Integrable (gluonLightConeProfile W ρ F v u i j)) :
    Integrable (gluonLightConeProfile W ρ F u v j i) :=
  h.of_eq_conj_neg (gluonLightConeProfile_swap W ρ F v u i j)

/-- The regular straight-link gluon correlator with both transverse indices open. The
phase is `exp(i x P⁺ s)` and the measure multiplying the fundamental colour trace is
`2 ds / (2π P⁺)`. At `P⁺ = 0` it takes the value zero by total division. -/
def regularGluonCorrelator (i j : Fin 2) (_h : Integrable (gluonLightConeProfile W ρ F v u i j))
    (x : ℝ) : ℂ :=
  (4 / (P⁺ : ℂ)) * momentumFractionFourier (gluonLightConeProfile W ρ F v u i j) (x * P⁺)

/-- The gluon correlator is the momentum-fraction Fourier transform with prefactor `4 / P⁺`. -/
theorem regularGluonCorrelator_def (i j : Fin 2)
    (h : Integrable (gluonLightConeProfile W ρ F v u i j)) (x : ℝ) :
    regularGluonCorrelator W ρ F v u i j h x =
      (4 / (P⁺ : ℂ)) * momentumFractionFourier (gluonLightConeProfile W ρ F v u i j) (x * P⁺) :=
  (rfl)

/-- The regular gluon correlator vanishes at zero average plus momentum. -/
theorem regularGluonCorrelator_eq_zero_of_plusComponent_eq_zero {i j : Fin 2}
    (h : Integrable (gluonLightConeProfile W ρ F v u i j)) (x : ℝ) (hP : P⁺ = 0) :
    regularGluonCorrelator W ρ F v u i j h x = 0 := by
  rw [regularGluonCorrelator_def, hP, Complex.ofReal_zero, div_zero, zero_mul]

/-- The gluon correlator as a longitudinal Fourier integral with its colour-trace prefactor. -/
theorem regularGluonCorrelator_eq_integral (i j : Fin 2)
    (h : Integrable (gluonLightConeProfile W ρ F v u i j)) (x : ℝ) :
    regularGluonCorrelator W ρ F v u i j h x =
      ((Real.pi : ℂ) * (P⁺ : ℂ))⁻¹ *
        ∫ s : ℝ, Complex.exp (↑(x * P⁺ * s) * Complex.I) *
          gluonLightConeProfile W ρ F v u i j s := by
  simp only [regularGluonCorrelator_def, momentumFractionFourier_eq_integral, _root_.mul_inv_rev,
    div_eq_mul_inv]
  ring

/-- Gauge transformations of the link and the fields leave the gluon correlator invariant. -/
@[simp]
theorem regularGluonCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) {i j : Fin 2}
    (h : Integrable (gluonLightConeProfile (Ω • W) ρ
      (fun a i => (Unitary.conjStarAlgAut ℂ _ (ρ (Ω a))).toAlgEquiv.toLinearMap.comp (F a i))
      v u i j)) (x : ℝ) :
    regularGluonCorrelator (Ω • W) ρ
      (fun a i => (Unitary.conjStarAlgAut ℂ _ (ρ (Ω a))).toAlgEquiv.toLinearMap.comp (F a i))
      v u i j h x =
      regularGluonCorrelator W ρ F v u i j
        ((integrable_gluonLightConeProfile_gaugeLink_smul_iff W ρ F v u Ω i j).mp h) x := by
  simp only [regularGluonCorrelator_eq_integral, gluonLightConeProfile_gaugeLink_smul]

/-- Exchanging the momenta and transposing the gluon indices conjugates the correlator
at the same momentum fraction. -/
theorem regularGluonCorrelator_swap {i j : Fin 2}
    (h : Integrable (gluonLightConeProfile W ρ F v u i j)) (x : ℝ) :
    regularGluonCorrelator W ρ F u v j i
        (integrable_gluonLightConeProfile_swap W ρ F v u h) x =
      conj (regularGluonCorrelator W ρ F v u i j h x) := by
  rw [regularGluonCorrelator_def, regularGluonCorrelator_def, add_comm p' p, map_mul,
    momentumFractionFourier_eq_conj_of_eq_conj_neg
    (gluonLightConeProfile_swap W ρ F v u i j)]
  simp only [map_div₀, map_ofNat, Complex.conj_ofReal]

/-- The `x`-weighted transverse gluon GTMD integral recovers the straight-link gluon correlator.
The longitudinal Fourier integral must be continuous at zero transverse separation, so that
transverse Fourier inversion identifies the pointwise value there. -/
theorem regularGluonCorrelator_eq_mul_integral_gtmd
    (L : GTMD.GluonLinkTopology) (Λ : ℝ) (i j : Fin 2) {x : ℝ}
    (hx : x ≠ 0) (hP : P⁺ ≠ 0)
    (h : Integrable (gluonLightConeProfile W ρ F v u i j))
    (hGTMD : Integrable (GTMD.gluonLightFrontProfile W ρ F L Λ v u i j))
    (hTransverse : Integrable (GTMD.regularGluonCorrelator W ρ F L Λ v u i j hGTMD x))
    (hc : ContinuousAt (fun zT => ∫ s : ℝ, Complex.exp (↑(x * P⁺ * s) * Complex.I) *
      GTMD.gluonLightFrontProfile W ρ F L Λ v u i j (s, zT)) 0) :
    regularGluonCorrelator W ρ F v u i j h x =
      (x : ℂ) * ∫ kT, GTMD.regularGluonCorrelator W ρ F L Λ v u i j hGTMD x kT := by
  have hNorm : (↑(4 * Real.pi ^ 3 * (x * P⁺) : ℝ) : ℂ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero)) (mul_ne_zero hx hP)))
  have hFourier : Integrable (GTMD.lightFrontFourier (x * P⁺) ·
      (GTMD.gluonLightFrontProfile W ρ F L Λ v u i j)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hNorm) _).mp (by
      rwa [← funext (GTMD.regularGluonCorrelator_def W ρ F L Λ v u i j hGTMD x)])
  simp only [regularGluonCorrelator_eq_integral, GTMD.regularGluonCorrelator_def,
    integral_const_mul, GTMD.integral_lightFrontFourier _ hGTMD hFourier hc,
    GTMD.gluonLightFrontProfile_mk_zero]
  generalize (∫ s : ℝ, Complex.exp (↑(x * P⁺ * s) * Complex.I) *
    gluonLightConeProfile W ρ F v u i j s) = amplitude
  push_cast
  field_simp [Real.pi_ne_zero, hx, hP]
  ring

end EpsilonEridani.Particles.Parton.GPD
