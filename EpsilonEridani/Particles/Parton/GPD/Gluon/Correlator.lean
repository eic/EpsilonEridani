/-
Copyright (c) 2026 witeg4 and the EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Particles.Parton.MomentumFractionFourier
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions

/-!
# Straight-link gluon light-cone correlator

In a light-front frame, the off-forward field-strength bilocal has two open transverse indices.
The outgoing and incoming components are joined by straight Wilson lines in the colour trace.
The components `F^{+i}` are linear maps from target states to colour matrices. The gauge
transformation acts on both fields and on the endpoint links.

The open indices retain the trace, antisymmetric and symmetric traceless channels for separate
helicity decompositions. The trace normalization is that of an `x`-weighted density.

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

/-- The open-index gluon bilocal for prescribed links. The colour trace pairs the adjointed
outgoing field at `a` with the incoming field at `b`, with `U` running from `a` to `b`
and `V` from `b` to `a`. -/
def gluonBilocalOfLinks (U V : G) (a b : Lorentz.Vector) (i j : Fin 2) (v u : H) : ℂ :=
  trace ((F a i v)ᴴ * (ρ U : Matrix c c ℂ) * F b j u * (ρ V : Matrix c c ℂ))

/-- The colour-trace formula for the gluon bilocal with prescribed links. -/
theorem gluonBilocalOfLinks_def (U V : G) (a b : Lorentz.Vector) (i j : Fin 2) (v u : H) :
    gluonBilocalOfLinks ρ F U V a b i j v u =
      trace ((F a i v)ᴴ * (ρ U : Matrix c c ℂ) * F b j u * (ρ V : Matrix c c ℂ)) := (rfl)

/-- Reversing each link and exchanging the fields and states conjugates the bilocal. -/
theorem gluonBilocalOfLinks_swap (U V : G) (a b : Lorentz.Vector) (i j : Fin 2) (v u : H) :
    gluonBilocalOfLinks ρ F U⁻¹ V⁻¹ b a j i u v =
      conj (gluonBilocalOfLinks ρ F U V a b i j v u) := by
  rw [gluonBilocalOfLinks_def, gluonBilocalOfLinks_def, ← Complex.star_def, ← trace_conjTranspose]
  simp only [map_inv, UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [trace_mul_comm ((ρ V : Matrix c c ℂ)ᴴ)]
  simp only [Matrix.mul_assoc]

/-- Conjugating the fields and transforming both links by their endpoint gauge elements
preserves the gluon bilocal. -/
@[simp]
theorem gluonBilocalOfLinks_mul_mul_inv (Ω : Lorentz.Vector → G) (U V : G)
    (a b : Lorentz.Vector) (i j : Fin 2) (v u : H) :
    gluonBilocalOfLinks ρ
      (fun a i => (Unitary.conjStarAlgAut ℂ _ (ρ (Ω a))).toAlgEquiv.toLinearMap.comp (F a i))
      (Ω a * U * (Ω b)⁻¹) (Ω b * V * (Ω a)⁻¹) a b i j v u =
      gluonBilocalOfLinks ρ F U V a b i j v u := by
  simp only [gluonBilocalOfLinks_def, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    StarAlgEquiv.coe_toAlgEquiv, Unitary.conjStarAlgAut_apply, map_mul, map_inv,
    UnitaryGroup.mul_val, UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  let A : Matrix c c ℂ := ρ (Ω a)
  let B : Matrix c c ℂ := ρ (Ω b)
  have ha : Aᴴ * A = 1 := UnitaryGroup.star_mul_self (ρ (Ω a))
  have hb : Bᴴ * B = 1 := UnitaryGroup.star_mul_self (ρ (Ω b))
  -- Regroup the products so each pair of endpoint matrices cancels.
  calc
    _ = trace (A * ((F a i v)ᴴ * (Aᴴ * A) * (ρ U : Matrix c c ℂ) * (Bᴴ * B) *
        F b j u * (Bᴴ * B) * (ρ V : Matrix c c ℂ)) * Aᴴ) := by
      congr 1
      dsimp only [A, B]
      noncomm_ring
    _ = trace ((F a i v)ᴴ * (ρ U : Matrix c c ℂ) * F b j u * (ρ V : Matrix c c ℂ)) := by
      rw [ha, hb]
      simp only [mul_one]
      rw [trace_mul_cycle, ha, one_mul]

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

local notation "P⁺" => plusComponent ((2⁻¹ : ℝ) • (p + p'))

/-- The straight-link `F^{+i} F^{+j}` profile at minus-coordinate separation `s`,
between outgoing state `v` and incoming state `u`. The two fundamental links act by
conjugation on the incoming colour matrix. -/
def gluonLightConeProfile (i j : Fin 2) (s : ℝ) : ℂ :=
  let a := ofLightFront 0 (-(s / 2)) 0
  let b := ofLightFront 0 (s / 2) 0
  gluonBilocalOfLinks ρ F (W a b) (W b a) a b i j v.val u.val

theorem gluonLightConeProfile_def (i j : Fin 2) (s : ℝ) :
    gluonLightConeProfile W ρ F v u i j s =
      let a := ofLightFront 0 (-(s / 2)) 0
      let b := ofLightFront 0 (s / 2) 0
      trace ((F a i v.val)ᴴ * (ρ (W a b) : Matrix c c ℂ) * F b j u.val *
        (ρ (W b a) : Matrix c c ℂ)) := (rfl)

/-- Gauge covariance of the fields and of the straight links gives gauge invariance of the
contracted colour trace. -/
@[simp]
theorem gluonLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (i j : Fin 2) (s : ℝ) :
    gluonLightConeProfile (Ω • W) ρ
      (fun a i => (Unitary.conjStarAlgAut ℂ _ (ρ (Ω a))).toAlgEquiv.toLinearMap.comp (F a i))
      v u i j s = gluonLightConeProfile W ρ F v u i j s := by
  simp only [gluonLightConeProfile, TMD.GaugeLink.smul_apply, gluonBilocalOfLinks_mul_mul_inv]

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
  let a := ofLightFront 0 (s / 2) 0
  let b := ofLightFront 0 (-(s / 2)) 0
  simpa only [gluonLightConeProfile, neg_div, neg_neg, ← W.apply_swap_eq_inv a b,
    ← W.apply_swap_eq_inv b a] using
    gluonBilocalOfLinks_swap ρ F (W a b) (W b a) a b i j v.val u.val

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

end EpsilonEridani.Particles.Parton.GPD
