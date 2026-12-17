/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkConstraint
public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Straight-link quark light-cone correlators

The quark field maps external states to colour-valued Dirac spinors, using the
`HigherTwist.QuarkSpinor` model. The spin endomorphism represents `γ⁰Γ`, and the Hermitian
pairing supplies the conjugation in the Dirac adjoint. `TMD.GaugeLink` gives the straight
transport from `b` to `a` as an external classical (c-number) link. Where the link is the
identity, as in light-cone gauge along the link direction, the formula reduces to the
link-free quark matrix element used in QCD.

The light-cone separation is `z = s n̂`, with `P · n̂ = 1`. The two fields are evaluated at
`-z/2` and `z/2` and Fourier transformed with phase `exp(i x s)` and measure `ds/(4π)`.
For the vector insertion, `γ⁺ dz⁻` becomes `γ·n̂ ds`. Rescaling the original direction
leaves this normalized formula invariant. The regular correlator takes a separation direction,
arbitrary external states supplied with the field at a fixed scale, and a proof that the
bilocal profile is integrable. The light-cone gauge and vector formulas specialize the
direction using off-forward kinematics.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac HigherTwist
open scoped InnerProductSpace ComplexConjugate Matrix FourierTransform

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-- The flavour-`f` quark bilocal between bra `v` and ket `u`, with an external classical
colour link. The spin endomorphism `A` represents `γ⁰Γ`. -/
def quarkBilocal (a b : Lorentz.Vector) (v u : H) : ℂ :=
  ∑ i, ⟪ψ f a v (chiralBasis.coord i),
    ρ (W a b) (QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i))⟫_ℂ

theorem quarkBilocal_def (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        ρ (W a b) (QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i))⟫_ℂ := (rfl)

/-- The bilocal expanded in chiral spin components. -/
theorem quarkBilocal_eq_sum (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  rw [quarkBilocal_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : chiralBasis.coord i ∘ₗ A =
      ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j • chiralBasis.coord j := by
    apply chiralBasis.ext
    intro j
    simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finsupp.single_apply]
  simp [QuarkSpinor.endLift_apply, h, inner_sum, inner_smul_right]

/-- Rescaling the spin insertion rescales the bilocal matrix element. -/
@[simp]
theorem quarkBilocal_smul_spin (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (c • A) f a b v u = c * quarkBilocal W ρ ψ A f a b v u := by
  simp only [quarkBilocal_eq_sum, map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- When the link is the identity the bilocal is the spin-weighted pairing of the fields. -/
theorem quarkBilocal_of_link_eq_one {a b : Lorentz.Vector} (h : W a b = 1) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  simp [quarkBilocal_def, h]

/-- Conjugation exchanges the states and endpoints and takes the adjoint of the spin insertion. -/
theorem quarkBilocal_swap (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (chiralAdjoint A) f b a u v = conj (quarkBilocal W ρ ψ A f a b v u) := by
  rw [quarkBilocal_eq_sum, quarkBilocal_eq_sum, Finset.sum_comm]
  simp only [map_sum, map_mul, chiralAdjoint_toMatrix, Matrix.conjTranspose_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_conj_symm, W.apply_swap_eq_inv a b, map_inv, LinearIsometryEquiv.coe_inv,
    ← LinearIsometryEquiv.inner_map_eq_flip]

/-- Simultaneous gauge transformation of the link and quark fields preserves the bilocal. -/
@[simp]
theorem quarkBilocal_gaugeLink_smul (Ω : Lorentz.Vector → G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a b v u = quarkBilocal W ρ ψ A f a b v u := by
  simp only [quarkBilocal_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, TMD.GaugeLink.smul_apply, map_mul,
    LinearIsometryEquiv.coe_mul, Function.comp_apply, map_inv, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

variable (nHat : Lorentz.Vector) (v u : H)

/-- The quark bilocal at symmetric endpoints along the separation direction `nHat`. -/
def quarkLightConeProfile (s : ℝ) : ℂ :=
  quarkBilocal W ρ ψ A f (-(s / 2) • nHat) ((s / 2) • nHat) v u

theorem quarkLightConeProfile_def (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f nHat v u s =
      quarkBilocal W ρ ψ A f (-(s / 2) • nHat) ((s / 2) • nHat) v u := (rfl)

/-- Taking the spin adjoint and exchanging the states conjugates and reflects the profile. -/
theorem quarkLightConeProfile_swap (s : ℝ) :
    quarkLightConeProfile W ρ ψ (chiralAdjoint A) f nHat u v s =
      conj (quarkLightConeProfile W ρ ψ A f nHat v u (-s)) := by
  simp only [quarkLightConeProfile_def, neg_div, neg_neg, quarkBilocal_swap]

variable (h : Integrable (quarkLightConeProfile W ρ ψ A f nHat v u))

/-- The regular momentum-space correlator between arbitrary states along `nHat`.
The inverse Fourier transform of the integrable bilocal profile is evaluated at `x/(2π)`
to use the phase `exp(i x s)`. -/
def quarkCorrelator (_h : Integrable (quarkLightConeProfile W ρ ψ A f nHat v u)) (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (quarkLightConeProfile W ρ ψ A f nHat v u) (x / (2 * Real.pi))

/-- The light-cone correlator uses the symmetric endpoints and the phase `exp(i x s)`. -/
theorem quarkCorrelator_eq_integral (x : ℝ) :
    quarkCorrelator W ρ ψ A f nHat v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        quarkLightConeProfile W ρ ψ A f nHat v u s := by
  rw [quarkCorrelator, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul, Real.inner_apply]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- Rescaling the spin insertion preserves integrability of the bilocal profile. -/
theorem integrable_quarkLightConeProfile_smul_spin
    (h : Integrable (quarkLightConeProfile W ρ ψ A f nHat v u)) (c : ℂ) :
    Integrable (quarkLightConeProfile W ρ ψ (c • A) f nHat v u) := by
  unfold quarkLightConeProfile at h ⊢
  simpa only [quarkBilocal_smul_spin] using h.const_mul c

/-- Rescaling the spin insertion rescales the momentum-space correlator. -/
@[simp]
theorem quarkCorrelator_smul_spin (c : ℂ) (x : ℝ) :
    quarkCorrelator W ρ ψ (c • A) f nHat v u
      (integrable_quarkLightConeProfile_smul_spin W ρ ψ A f nHat v u h c) x =
        c * quarkCorrelator W ρ ψ A f nHat v u h x := by
  simp only [quarkCorrelator_eq_integral, quarkLightConeProfile_def, quarkBilocal_smul_spin,
    mul_left_comm _ c, integral_const_mul]

/-- Simultaneous gauge transformation of the link and quark fields preserves integrability. -/
theorem integrable_quarkLightConeProfile_gaugeLink_smul
    (h : Integrable (quarkLightConeProfile W ρ ψ A f nHat v u)) (Ω : Lorentz.Vector → G) :
    Integrable (quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f nHat v u) := by
  unfold quarkLightConeProfile at h ⊢
  simpa only [quarkBilocal_gaugeLink_smul] using h

/-- Simultaneous gauge transformation of the link and fields preserves the correlator. -/
@[simp]
theorem quarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ) :
    quarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f nHat v u (integrable_quarkLightConeProfile_gaugeLink_smul W ρ ψ A f nHat v u h Ω) x =
        quarkCorrelator W ρ ψ A f nHat v u h x := by
  simp only [quarkCorrelator_eq_integral, quarkLightConeProfile_def, quarkBilocal_gaugeLink_smul]

/-- The exchanged profile with adjoint spin insertion is integrable. -/
theorem integrable_quarkLightConeProfile_swap
    (h : Integrable (quarkLightConeProfile W ρ ψ A f nHat v u)) :
    Integrable (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f nHat u v) := by
  change Integrable (fun s => quarkLightConeProfile W ρ ψ (chiralAdjoint A) f nHat u v s)
  simp only [quarkLightConeProfile_swap]
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hNeg

/-- Exchanging bra and ket and taking the spin adjoint conjugates the correlator. -/
theorem quarkCorrelator_swap (x : ℝ) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f nHat u v
      (integrable_quarkLightConeProfile_swap W ρ ψ A f nHat v u h) x =
        conj (quarkCorrelator W ρ ψ A f nHat v u h x) := by
  rw [quarkCorrelator_eq_integral, quarkCorrelator_eq_integral, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_conj,
      quarkLightConeProfile_swap, Complex.ofReal_neg, neg_mul, neg_neg]

variable {M : ℝ} (K : OffForwardKinematics 3 M)

/-- In light-cone gauge, both endpoints lie on the gauge direction and the link drops out of
the Fourier integrand. -/
theorem quarkCorrelator_eq_integral_of_isAxialGauge (hW : W.IsAxialGauge K.n)
    (hK : Integrable (quarkLightConeProfile W ρ ψ A f K.normalizedLightConeDirection v u)) (x : ℝ) :
    quarkCorrelator W ρ ψ A f K.normalizedLightConeDirection v u hK x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v (chiralBasis.coord i),
          QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u)
            (chiralBasis.coord i)⟫_ℂ := by
  rw [quarkCorrelator_eq_integral]
  simp only [quarkLightConeProfile_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [quarkBilocal_of_link_eq_one W ρ ψ A f
    (hW.apply_eq_one_of_sub_eq_smul (t := s * ⟪K.n, K.avgMomentum⟫ₘ⁻¹) ?_)]
  rw [K.normalizedLightConeDirection_def, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- The vector correlator in the original light-cone coordinate `z^-` along `n`.
The change of variables `s = (n · P) z^-` cancels the inverse momentum in `n̂` against the
Jacobian of the integral. -/
theorem quarkCorrelator_vector_eq_integral
    (hK : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K.normalizedLightConeDirection v u))
    (x : ℝ) :
    quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f
        K.normalizedLightConeDirection v u hK x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ,
        Complex.exp (↑(x * ⟪K.n, K.avgMomentum⟫ₘ * z) * Complex.I) *
          quarkBilocal W ρ ψ (vectorSpinInsertion K.n) f (-(z / 2) • K.n) ((z / 2) • K.n) v u := by
  set pPlus := ⟪K.n, K.avgMomentum⟫ₘ with hpPlus
  have hp : 0 < pPlus := K.minkowskiProduct_n_avgMomentum_pos
  rw [quarkCorrelator_eq_integral]
  simp only [quarkLightConeProfile_def]
  congr 1
  have hpℂ : (pPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hj (g : ℝ → ℂ) : (∫ s, g s) = (pPlus : ℂ) * ∫ z, g (pPlus * z) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp)]
    simp only [Complex.real_smul, Complex.ofReal_inv]
    field_simp
  rw [hj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hz : pPlus * z / 2 * pPlus⁻¹ = z / 2 := by
    field_simp [hp.ne']
  simp only [K.normalizedLightConeDirection_def, ← hpPlus, vectorSpinInsertion_smul,
    Complex.ofReal_inv, smul_smul, neg_mul, hz, quarkBilocal_smul_spin, mul_assoc]
  field_simp

/-- Exchanging bra and ket conjugates the vector correlator with the same spin insertion. -/
theorem quarkCorrelator_vector_swap
    (hV : Integrable (quarkLightConeProfile W ρ ψ (vectorSpinInsertion nHat) f nHat v u)) (x : ℝ) :
    quarkCorrelator W ρ ψ (vectorSpinInsertion nHat) f nHat u v
      (by simpa only [chiralAdjoint_vectorSpinInsertion] using
        integrable_quarkLightConeProfile_swap W ρ ψ (vectorSpinInsertion nHat) f nHat v u hV) x =
        conj (quarkCorrelator W ρ ψ (vectorSpinInsertion nHat) f nHat v u hV x) := by
  simpa only [chiralAdjoint_vectorSpinInsertion] using
    quarkCorrelator_swap W ρ ψ (vectorSpinInsertion nHat) f nHat v u hV x

end EpsilonEridani.Particles.Parton.GPD
