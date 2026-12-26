/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import EpsilonEridani.Particles.Parton.GPD.LocalOperator
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkConstraint
import EpsilonEridani.Mathematics.Analysis.Fourier.SchwartzExtensions
import EpsilonEridani.Relativity.Fermions.Dirac.Chirality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Equation-of-motion relations for quark light-cone correlators

The bad component `ψ₋` of a quark field is not independent: by the Dirac equation
`2i D⁺ ψ₋ = (i/D_T + m) γ⁺ ψ₊`. Inside a light-cone correlator the derivative along the link becomes
the momentum fraction, so a correlator containing `ψ₋` is `1/x` times correlators of good
components, one with a transverse covariant derivative and one with a quark mass. These are the
equation-of-motion relations between twist-three and leading-twist functions.

The field-theoretic model is the one of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the quark
field maps external states to colour-valued Dirac spinors, the link is external, and the spin
endomorphism `A` represents `γ⁰Γ`. The bra field sits at the left end of the link. The relation is
derived in three steps.

* In position space, `hasDerivAt_quarkBilocal_mul_badProjector` gives the derivative of the bilocal
  of the bad component along the link. No property of the states is used.
* In momentum space, for off-forward states of skewness `ξ`,
  `(x + ξ) Φ[A P₋] = ½ (Φ_D[A] + m Φ[A γ⁺])`. This is
  `smulLeftCLM_quarkCorrelator_mul_badProjector_apply` for tempered distributions and
  `add_skewness_mul_regularQuarkCorrelator_mul_badProjector` pointwise, for integrable profiles.
* In a forward matrix element between a state and itself, an insertion pairing good with bad
  components is `A P₋` plus its adjoint, so that `x Φ[A] = Re (Φ_D[A] + m Φ[A γ⁺])`
  (`mul_regularQuarkCorrelator_eq_re_of_p_eq_pPrime`).

The twist-three structures `1`, `γ_T γ⁵` and `iσ^{+-} γ⁵` give the relations for `e`, `g_T` and
`h_L`. Their mass terms are the leading-twist structures `γ⁺`, `iσ^{T+} γ⁵` and `γ⁺γ⁵`, of `f₁`,
`h₁` and `g₁`, each with coefficient exactly `m`.

The term `Φ_D` is the correlator of `ψ†(a) A 𝒲[a, b] i/D_T γ⁺ ψ(b)`, with the derivative acting on a
quark field at the end of the link. Trading it for transverse moments and for correlators with a
field-strength insertion between the quark fields needs the transverse derivative of the link, and
is not done here.

Translation covariance along the light-cone direction is a hypothesis on the link and on the fields
in the two external states. With it, a profile is a phase times a matrix element of the
one-parameter group of transports along the link. For a continuous link in a finite-dimensional
colour space that is an almost periodic function, which is integrable only if it vanishes. The
pointwise statements therefore have content for models whose colour space `C` also carries the
state left behind by the annihilated quark. The statements in position space and for tempered
distributions have no such restriction.

## References

* R. L. Jaffe and X.-D. Ji, *Chiral-odd parton distributions and Drell-Yan processes*,
  Nucl. Phys. B375 (1992) 527.
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for polarized
  deep-inelastic leptoproduction*, Nucl. Phys. B461 (1996) 197.
* A. Bacchetta, M. Diehl, K. Goeke, A. Metz, P. J. Mulders and M. Schlegel, *Semi-inclusive deep
  inelastic scattering at small transverse momentum*, JHEP 0702 (2007) 093.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LinearMap.BilinForm GPD
open scoped InnerProductSpace ComplexConjugate FourierTransform

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C) (m : ℝ)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-! ### Bilocals with a covariant derivative -/

/-- The quark bilocal `ψ†(a) A 𝒲[a, b] D_w ψ(b)` with a covariant derivative along `w` acting on
the quark field at `b`, between bra `v` and ket `u`. The spin endomorphism `A` represents
`γ⁰Γ`. -/
def quarkBilocalCovariantDeriv (w a b : Lorentz.Vector) (v u : H) : ℂ :=
  ∑ i, ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (W.covariantDerivAlong ρ b w
    (fun s => QuarkSpinor.endLift A (ψ f (b + s • w) u) (chiralBasis.coord i)) 0)⟫_ℂ

theorem quarkBilocalCovariantDeriv_def (w a b : Lorentz.Vector) (v u : H) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (W.covariantDerivAlong ρ b w
        (fun s => QuarkSpinor.endLift A (ψ f (b + s • w) u) (chiralBasis.coord i)) 0)⟫_ℂ := (rfl)

/-- At coincident points the bilocal with a covariant derivative is the local quark bilinear with
one covariant derivative. -/
@[simp]
theorem quarkBilocalCovariantDeriv_self (w a : Lorentz.Vector) (v u : H) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a a v u =
      localCovariantBilinear W ρ ψ A f a w v u 1 := by
  simp [quarkBilocalCovariantDeriv_def, localCovariantBilinear_def]

/-- Rescaling the spin insertion rescales the bilocal with a covariant derivative. -/
@[simp]
theorem quarkBilocalCovariantDeriv_smul_spin (c : ℂ) (w a b : Lorentz.Vector) (v u : H) :
    quarkBilocalCovariantDeriv W ρ ψ (c • A) f w a b v u =
      c * quarkBilocalCovariantDeriv W ρ ψ A f w a b v u := by
  simp only [quarkBilocalCovariantDeriv_def, map_smul, LinearMap.smul_apply,
    W.covariantDerivAlong_const_smul, inner_smul_right, Finset.mul_sum]

/-- Simultaneous gauge transformation of the link and quark fields preserves the bilocal with a
covariant derivative. -/
@[simp]
theorem quarkBilocalCovariantDeriv_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (w a b : Lorentz.Vector) (v u : H) :
    quarkBilocalCovariantDeriv (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f w a b v u = quarkBilocalCovariantDeriv W ρ ψ A f w a b v u := by
  have hCov := W.covariantDerivAlong_smul ρ b w Ω
  simp only [quarkBilocalCovariantDeriv_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    hCov, zero_smul, add_zero, W.map_smul_apply_map_apply, LinearIsometryEquiv.inner_map_map]

/-- The bilocal `ψ†(a) A 𝒲[a, b] i/D_T γ⁺ ψ(b)`, in which the transverse Dirac operator acts on
the good component of the quark field at `b`. -/
def quarkBilocalTransverseDirac (a b : Lorentz.Vector) (v u : H) : ℂ :=
  Complex.I * ∑ μ : Fin 1 ⊕ Fin 3, quarkBilocalCovariantDeriv W ρ ψ
    (A * (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus)) f
    (L.transverseProj (minkowskiMatrix μ μ • basis μ)) a b v u

theorem quarkBilocalTransverseDirac_def (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ A f a b v u =
      Complex.I * ∑ μ : Fin 1 ⊕ Fin 3, quarkBilocalCovariantDeriv W ρ ψ
        (A * (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus)) f
        (L.transverseProj (minkowskiMatrix μ μ • basis μ)) a b v u := (rfl)

/-- Rescaling the spin insertion rescales the transverse Dirac bilocal. -/
@[simp]
theorem quarkBilocalTransverseDirac_smul_spin (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ (c • A) f a b v u =
      c * quarkBilocalTransverseDirac L W ρ ψ A f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, smul_mul_assoc,
    quarkBilocalCovariantDeriv_smul_spin, ← Finset.mul_sum, mul_left_comm]

/-- Simultaneous gauge transformation of the link and quark fields preserves the transverse Dirac
bilocal. -/
@[simp]
theorem quarkBilocalTransverseDirac_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a b v u = quarkBilocalTransverseDirac L W ρ ψ A f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, quarkBilocalCovariantDeriv_gaugeLink_smul]

/-- Pairing the source of the light-cone constraint with the quark field at `a` gives the
transverse Dirac bilocal and the mass term. -/
private theorem sum_inner_badComponentSource (a b : Lorentz.Vector) (v u : H) :
    ∑ i, ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (badComponentSource L W ρ m
        (fun z => ψ f z u) b (chiralBasis.coord i ∘ₗ A))⟫_ℂ =
      (2 * Complex.I)⁻¹ * (quarkBilocalTransverseDirac L W ρ ψ A f a b v u +
        m * quarkBilocal W ρ ψ (A * gammaMatrix L.nMinus) f a b v u) := by
  -- Keep explicit proofs of composition rewrites so the kernel need not reduce gamma matrices.
  simp -implicitDefEqProofs only [badComponentSource_apply, quarkBilocalTransverseDirac_def,
    quarkBilocalCovariantDeriv_def, quarkBilocal_def, quarkBilocalOfLink_def,
    quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, map_smul, map_add, map_sum, inner_smul_right,
    inner_add_right, inner_sum, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]

/-- **The equation of motion on the light cone.** Along the light-like direction `n₋` the
derivative of the bilocal of the bad quark component is given by the transverse Dirac bilocal and
the mass term, `2i ∂_t ψ†(x) A 𝒲 ψ₋(x + t n₋) = ψ†(x) A 𝒲 (i/D_T + m) γ⁺ ψ(x + t n₋)`. -/
theorem hasDerivAt_quarkBilocal_mul_badProjector {x : Lorentz.Vector} {t : ℝ} (v : H) {u : H}
    (h : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u) (x + t • L.nMinus)) :
    HasDerivAt (fun s : ℝ => quarkBilocal W ρ ψ (A * L.badProjector) f x (x + s • L.nMinus) v u)
      ((2 * Complex.I)⁻¹ * (quarkBilocalTransverseDirac L W ρ ψ A f x (x + t • L.nMinus) v u +
        m * quarkBilocal W ρ ψ (A * gammaMatrix L.nMinus) f x (x + t • L.nMinus) v u)) t := by
  have hd (i) := (hasDerivAt_const t (ψ f x v (chiralBasis.coord i))).inner ℂ
    (h.hasDerivAt_badComponent L (chiralBasis.coord i ∘ₗ A))
  rw [← sum_inner_badComponentSource]
  simpa -implicitDefEqProofs only [quarkBilocal_def, quarkBilocalOfLink_def,
    quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, HigherTwist.QuarkSpinor.badComponent_apply,
    Module.End.mul_eq_comp, LinearMap.comp_assoc, inner_zero_left, add_zero] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i

/-! ### Light-cone profiles and correlators -/

variable {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- When the link and the fields obey translation covariance, shifting both endpoints gives the
relative translation phase of the outgoing and incoming states. -/
theorem quarkBilocalCovariantDeriv_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (w a b c : Lorentz.Vector)
    (hlink : ∀ x y, W (x + c) (y + c) = W x y)
    (hbra : ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) = ψ f a v.val)
    (hket : ∀ z, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) = ψ f z u.val) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocalCovariantDeriv W ρ ψ A f w (a + c) (b + c) v.val u.val := by
  have hcov (i) : W.covariantDerivAlong ρ (b + c) w (fun s => QuarkSpinor.endLift A
      (ψ f (b + c + s • w) (T (Multiplicative.ofAdd c) u.val)) (chiralBasis.coord i)) 0 =
      W.covariantDerivAlong ρ b w (fun s => QuarkSpinor.endLift A
        (ψ f (b + s • w) u.val) (chiralBasis.coord i)) 0 := by
    simp only [TMD.GaugeLink.covariantDerivAlong_def, add_right_comm b c, hket, hlink]
  have heq : ∑ i, ⟪ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) (chiralBasis.coord i),
      ρ (W (a + c) (b + c)) (W.covariantDerivAlong ρ (b + c) w (fun s => QuarkSpinor.endLift A
        (ψ f (b + c + s • w) (T (Multiplicative.ofAdd c) u.val)) (chiralBasis.coord i)) 0)⟫_ℂ =
      quarkBilocalCovariantDeriv W ρ ψ A f w a b v.val u.val := by
    simp only [hcov, hbra, hlink, quarkBilocalCovariantDeriv_def]
  rw [v.property c, u.property c] at heq
  rw [← heq, quarkBilocalCovariantDeriv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, LinearMap.smul_apply, W.covariantDerivAlong_const_smul, inner_smul_left,
    inner_smul_right]
  ring

/-- When the link and the fields obey translation covariance, shifting both endpoints of the
transverse Dirac bilocal gives the relative translation phase of the two states. -/
theorem quarkBilocalTransverseDirac_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (a b c : Lorentz.Vector)
    (hlink : ∀ x y, W (x + c) (y + c) = W x y)
    (hbra : ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) = ψ f a v.val)
    (hket : ∀ z, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) = ψ f z u.val) :
    quarkBilocalTransverseDirac L W ρ ψ A f a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocalTransverseDirac L W ρ ψ A f (a + c) (b + c) v.val u.val := by
  rw [quarkBilocalTransverseDirac_def, quarkBilocalTransverseDirac_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    quarkBilocalCovariantDeriv_translate W ρ ψ _ f v u _ a b c hlink hbra hket

variable (K : OffForwardKinematics 3 M)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)

/-- The transverse Dirac bilocal at symmetric endpoints along the normalized light-cone direction,
between the outgoing state of momentum `p'` and the incoming state of momentum `p`. -/
def transverseDiracLightConeProfile (s : ℝ) : ℂ :=
  quarkBilocalTransverseDirac L W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection) v.val u.val

theorem transverseDiracLightConeProfile_def (s : ℝ) :
    transverseDiracLightConeProfile L W ρ ψ A f K v u s =
      quarkBilocalTransverseDirac L W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection) v.val u.val := (rfl)

/-- Simultaneous gauge transformation of the link and quark fields preserves the profile. -/
@[simp]
theorem transverseDiracLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (s : ℝ) :
    transverseDiracLightConeProfile L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u s = transverseDiracLightConeProfile L W ρ ψ A f K v u s := by
  simp only [transverseDiracLightConeProfile_def, quarkBilocalTransverseDirac_gaugeLink_smul]

/-- The function of the momentum fraction `x` representing the correlator of the transverse Dirac
bilocal, for an integrable profile, with the phase `exp(i x s)` and the measure `ds/(4π)` of
`GPD.regularQuarkCorrelator`. -/
def regularTransverseDiracCorrelator
    (_h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (transverseDiracLightConeProfile L W ρ ψ A f K v u)
    (x / (2 * Real.pi))

theorem regularTransverseDiracCorrelator_def
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (transverseDiracLightConeProfile L W ρ ψ A f K v u)
        (x / (2 * Real.pi)) := (rfl)

/-- The transverse Dirac correlator as a light-cone Fourier integral. -/
theorem regularTransverseDiracCorrelator_eq_integral
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        transverseDiracLightConeProfile L W ρ ψ A f K v u s := by
  rw [regularTransverseDiracCorrelator_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul, Real.inner_apply]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- A simultaneous gauge transformation of the link and quark fields preserves integrability of
the transverse Dirac profile. -/
theorem integrable_transverseDiracLightConeProfile_gaugeLink_smul
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (Ω : Lorentz.Vector → G) :
    Integrable (transverseDiracLightConeProfile L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u) :=
  h.congr (.of_forall fun s =>
    (transverseDiracLightConeProfile_gaugeLink_smul L W ρ ψ A f K v u Ω s).symm)

/-- Simultaneous gauge transformation of the link and quark fields preserves the transverse Dirac
correlator. -/
@[simp]
theorem regularTransverseDiracCorrelator_gaugeLink_smul
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (Ω : Lorentz.Vector → G) (x : ℝ) :
    regularTransverseDiracCorrelator L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u (integrable_transverseDiracLightConeProfile_gaugeLink_smul L W ρ ψ A f K v u h Ω)
      x = regularTransverseDiracCorrelator L W ρ ψ A f K v u h x := by
  simp only [regularTransverseDiracCorrelator_eq_integral,
    transverseDiracLightConeProfile_gaugeLink_smul]

variable {L W ρ m ψ A f K v u}

/-- The relative phase of the two states under a shift by half the light-cone separation. -/
private theorem conj_exp_mul_exp_half (s : ℝ) :
    conj (Complex.exp (↑⟪K.pPrime, (s / 2) • K.normalizedLightConeDirection⟫ₘ * Complex.I)) *
      Complex.exp (↑⟪K.p, (s / 2) • K.normalizedLightConeDirection⟫ₘ * Complex.I) =
      Complex.exp ((K.skewness * Complex.I) * s) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_smul, smul_eq_mul, K.minkowskiProduct_pPrime_normalizedLightConeDirection_eq,
    K.minkowskiProduct_p_normalizedLightConeDirection_eq, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf

/-- Integration by parts against a weight `g` with derivative `i g'`, for a profile `φ` that obeys
the equation of motion with source `D + m B`. -/
private theorem integral_add_mul_eq_of_hasDerivAt {φ D B g g' : ℝ → ℂ} {ξ μ : ℂ}
    (hφ : ∀ s, HasDerivAt φ (ξ * Complex.I * φ s + (2 * Complex.I)⁻¹ * (D s + μ * B s)) s)
    (hg : ∀ s, HasDerivAt g (Complex.I * g' s) s)
    (hgφ : Integrable fun s => g s * φ s) (hgφ' : Integrable fun s => g' s * φ s)
    (hgD : Integrable fun s => g s * D s) (hgB : Integrable fun s => g s * B s) :
    ∫ s, (g' s + ξ * g s) * φ s = 2⁻¹ * ((∫ s, g s * D s) + μ * ∫ s, g s * B s) := by
  have hsplit (s : ℝ) : g s * (ξ * Complex.I * φ s + (2 * Complex.I)⁻¹ * (D s + μ * B s)) =
      ξ * Complex.I * (g s * φ s) + (2 * Complex.I)⁻¹ * (g s * D s + μ * (g s * B s)) := by
    ring
  have hsource : Integrable fun s => g s * D s + μ * (g s * B s) := hgD.add (hgB.const_mul μ)
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable (fun s _ => hg s) (fun s _ => hφ s)
    (((hgφ.const_mul (ξ * Complex.I)).add (hsource.const_mul (2 * Complex.I)⁻¹)).congr
      (.of_forall fun s => (hsplit s).symm))
    (by simpa only [Pi.mul_def, mul_assoc] using hgφ'.const_mul Complex.I) hgφ
  simp only [hsplit, mul_assoc Complex.I] at hparts
  rw [integral_add (hgφ.const_mul _) (hsource.const_mul _)] at hparts
  simp only [integral_const_mul] at hparts
  rw [integral_add hgD (hgB.const_mul μ), integral_const_mul, mul_inv, Complex.inv_I] at hparts
  simp only [add_mul, mul_assoc ξ]
  rw [integral_add hgφ' (hgφ.const_mul ξ), integral_const_mul]
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  linear_combination hparts

/-- Differentiating the light-cone Fourier integral of a Schwartz function multiplies the function
by `i x`. -/
private theorem hasDerivAt_integral_exp_mul_schwartz (φ : SchwartzMap ℝ ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x)
      (Complex.I * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)) s := by
  have hxφ : Integrable fun x : ℝ => (x : ℂ) * φ x := by
    refine (φ.integrable_pow_mul volume 1).mono (by fun_prop) (.of_forall fun x => ?_)
    simp
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => Complex.exp (↑(x * s) * Complex.I) * φ x)
    (F' := fun s x => Complex.I * (Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)))
    (bound := fun x : ℝ => ‖(x : ℂ) * φ x‖)
    Filter.univ_mem (.of_forall fun s => by fun_prop)
    (φ.integrable.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le))
    (by fun_prop) (.of_forall fun x t _ => ?_) hxφ.norm (.of_forall fun x t _ => ?_)).2
  · rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have h := ((((hasDerivAt_id t).const_mul x).ofReal_comp.mul_const Complex.I).cexp).mul_const
      (φ x)
    refine h.congr_deriv ?_
    simp only [id, mul_one]
    ring

section Translation

variable
  (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
    (b + t • K.normalizedLightConeDirection) = W a b)
  (hv : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
    (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) v.val) = ψ f z v.val)
  (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
    (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
include hW hv hu

/-- Moving the left endpoint of the light-cone profile to the origin gives the phase
`exp(i ξ s)`. -/
private theorem quarkLightConeProfile_eq_exp_mul (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s = Complex.exp ((K.skewness * Complex.I) * s) *
      quarkBilocal W ρ ψ A f 0 (s • K.normalizedLightConeDirection) v.val u.val := by
  rw [quarkLightConeProfile_def, quarkBilocal_translate W ρ ψ A f v u _ _
    ((s / 2) • K.normalizedLightConeDirection) (hW _ _ _) (hv _ _) (hu _ _),
    conj_exp_mul_exp_half, ← add_smul, ← add_smul, neg_add_cancel,
    add_halves, zero_smul]

/-- Moving the left endpoint of the transverse Dirac profile to the origin gives the phase
`exp(i ξ s)`. -/
private theorem transverseDiracLightConeProfile_eq_exp_mul (s : ℝ) :
    transverseDiracLightConeProfile L W ρ ψ A f K v u s =
      Complex.exp ((K.skewness * Complex.I) * s) * quarkBilocalTransverseDirac L W ρ ψ A f 0
        (s • K.normalizedLightConeDirection) v.val u.val := by
  rw [transverseDiracLightConeProfile_def, quarkBilocalTransverseDirac_translate L W ρ ψ A f v u
    _ _ ((s / 2) • K.normalizedLightConeDirection) (hW _) (hv _ _) (hu _),
    conj_exp_mul_exp_half, ← add_smul, ← add_smul, neg_add_cancel,
    add_halves, zero_smul]

/-- The equation of motion for the light-cone profile of the bad quark component. The first term
is the derivative of the relative translation phase of the two states. -/
theorem hasDerivAt_quarkLightConeProfile_mul_badProjector
    (hn : L.nMinus = K.normalizedLightConeDirection) {s : ℝ}
    (h : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection)) :
    HasDerivAt (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u)
      (K.skewness * Complex.I * quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s +
        (2 * Complex.I)⁻¹ * (transverseDiracLightConeProfile L W ρ ψ A f K v u s +
          m * quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u s)) s := by
  rw [← hn, ← zero_add (s • L.nMinus)] at h
  have hB := hasDerivAt_quarkBilocal_mul_badProjector L W ρ m ψ A f v.val h
  have hE : HasDerivAt (fun s : ℝ => Complex.exp ((K.skewness * Complex.I) * s))
      (Complex.exp ((K.skewness * Complex.I) * s) * (K.skewness * Complex.I)) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (K.skewness * Complex.I)).cexp
  have hP := hE.mul hB
  simp only [zero_add, hn] at hP
  rw [funext (quarkLightConeProfile_eq_exp_mul (ρ := ρ) (A := A * L.badProjector) hW hv hu)]
  refine hP.congr_deriv ?_
  rw [transverseDiracLightConeProfile_eq_exp_mul hW hv hu,
    quarkLightConeProfile_eq_exp_mul hW hv hu, hn]
  ring

/-- **The equation of motion in momentum space.** The correlator of the bad component of the quark
field at the right end is the transverse Dirac correlator and the mass term, multiplied by the
inverse of twice the momentum fraction `x + ξ` of that field. -/
theorem add_skewness_mul_regularQuarkCorrelator_mul_badProjector
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u)) (x : ℝ) :
    ((x : ℂ) + K.skewness) *
        regularQuarkCorrelator W ρ ψ (A * L.badProjector) f K v u hbad x =
      2⁻¹ * (regularTransverseDiracCorrelator L W ρ ψ A f K v u hD x +
        m * regularQuarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K v u hm x) := by
  have he (s : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (↑(x * s) * Complex.I))
      (Complex.I * (x * Complex.exp (↑(x * s) * Complex.I))) s := by
    refine (((hasDerivAt_id s).const_mul x).ofReal_comp.mul_const Complex.I).cexp.congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hphase {φ : ℝ → ℂ} (hφ : Integrable φ) :
      Integrable (fun s : ℝ => Complex.exp (↑(x * s) * Complex.I) * φ s) :=
    hφ.bdd_mul (c := 1) (by fun_prop) (.of_forall fun s => (Complex.norm_exp_ofReal_mul_I _).le)
  have hparts := integral_add_mul_eq_of_hasDerivAt
    (fun s => hasDerivAt_quarkLightConeProfile_mul_badProjector (A := A) hW hv hu hn (h s)) he
    (hphase hbad) (by simpa only [mul_assoc] using (hphase hbad).const_mul (x : ℂ))
    (hphase hD) (hphase hm)
  simp only [← add_mul, mul_assoc, integral_const_mul] at hparts
  simp only [regularQuarkCorrelator_eq_integral, regularTransverseDiracCorrelator_eq_integral]
  linear_combination (4 * (Real.pi : ℂ))⁻¹ * hparts

/-- **The equation of motion as an identity of tempered distributions in the momentum fraction**,
tested against a Schwartz function `φ`. The profiles need not be integrable. The first term on the
right is the pairing of `φ` with the correlator of the transverse Dirac bilocal, written as in
`GPD.quarkCorrelator_apply`. -/
theorem smulLeftCLM_quarkCorrelator_mul_badProjector_apply
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    {Dbad Dm : TemperedDistribution ℝ ℂ}
    (hbad : RepresentsQuarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u Dbad)
    (hD : ∀ φ : SchwartzMap ℝ ℂ,
      Integrable fun s => φ s * transverseDiracLightConeProfile L W ρ ψ A f K v u s)
    (hm : RepresentsQuarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u Dm)
    (φ : SchwartzMap ℝ ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) + K.skewness)
        (quarkCorrelator W ρ ψ (A * L.badProjector) f K v u Dbad hbad) φ =
      2⁻¹ * ((4 * (Real.pi : ℂ))⁻¹ * (∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          transverseDiracLightConeProfile L W ρ ψ A f K v u s) +
        m * quarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K v u Dm hm φ) := by
  have hx : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hxξ : (fun x : ℝ => (x : ℂ) + K.skewness).HasTemperateGrowth := by fun_prop
  -- The light-cone Fourier integral of a test function is again a test function.
  have hF {q : ℝ → ℂ} (hq : ∀ χ : SchwartzMap ℝ ℂ, Integrable fun s => χ s * q s)
      (χ : SchwartzMap ℝ ℂ) :
      Integrable fun s : ℝ => (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * χ x) * q s := by
    refine ((hq (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi) (by positivity))) χ))).const_mul (2 * (Real.pi : ℂ))).congr
      (.of_forall fun s => ?_)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply]
    rw [mul_assoc (2 * (Real.pi : ℂ))⁻¹, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero hpi)]
  have hbad' := fun χ => ((representsQuarkLightConeProfile_iff W ρ ψ _ f K v u).1 hbad χ).1
  have hm' := fun χ => ((representsQuarkLightConeProfile_iff W ρ ψ _ f K v u).1 hm χ).1
  have hparts := integral_add_mul_eq_of_hasDerivAt
    (fun s => hasDerivAt_quarkLightConeProfile_mul_badProjector (A := A) hW hv hu hn (h s))
    (hasDerivAt_integral_exp_mul_schwartz φ) (hF hbad' φ)
    (by simpa only [SchwartzMap.smulLeftCLM_apply_apply hx, smul_eq_mul] using
      hF hbad' (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ))
    (hF hD φ) (hF hm' φ)
  have hphase (χ : SchwartzMap ℝ ℂ) (s : ℝ) :
      Integrable fun x : ℝ => Complex.exp (↑(x * s) * Complex.I) * χ x :=
    χ.integrable.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hsplit (s : ℝ) : ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) *
      (((x : ℂ) + K.skewness) * φ x) =
      (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)) +
        K.skewness * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x := by
    have hxφ := hphase (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ) s
    simp only [SchwartzMap.smulLeftCLM_apply_apply hx, smul_eq_mul] at hxφ
    simp only [add_mul, mul_add, mul_left_comm _ (K.skewness : ℂ)]
    rw [integral_add hxφ ((hphase φ s).const_mul _), integral_const_mul]
  rw [TemperedDistribution.smulLeftCLM_apply_apply, quarkCorrelator_apply, quarkCorrelator_apply]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hxξ, smul_eq_mul, hsplit, hparts]
  ring

end Translation

/-! ### Forward matrix elements and the twist-three structures -/

section Forward

variable {u : MomentumEigenstate T K.p} (hp : K.p = K.pPrime)

/-- If the adjoint of `A P₋` is `A P₊`, integrability of the profile of `A P₋` in a forward matrix
element gives integrability of the profile of `A`. -/
theorem integrable_quarkLightConeProfile_of_mul_badProjector
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) u)) :
    Integrable (quarkLightConeProfile W ρ ψ A f K (u.cast hp) u) := by
  have h := integrable_quarkLightConeProfile_add_spin W ρ ψ _ f K (u.cast hp) u hbad
    (integrable_quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime W ρ ψ _ f K u hp hbad)
  rwa [hA, ← mul_add, L.badProjector_add_goodProjector, mul_one] at h

/-- **The equation-of-motion relation for a correlator pairing good with bad quark components**, in
a forward matrix element between a state and itself: `x Φ[A](x) = Re (Φ_D[A](x) + m Φ[A γ⁺](x))`,
with `Φ_D` the correlator of the transverse Dirac operator. The condition on `A` says that `A` is
self-adjoint and has no matrix elements between two good or two bad spinors; it holds for the
twist-three structures `1`, `γ_T γ⁵` and `iσ^{+-} γ⁵`. -/
theorem mul_regularQuarkCorrelator_eq_re_of_p_eq_pPrime
    (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
      (b + t • K.normalizedLightConeDirection) = W a b)
    (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
      (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K (u.cast hp) u))
    (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector hp hA hbad) x =
      ((regularTransverseDiracCorrelator L W ρ ψ A f K (u.cast hp) u hD x +
        m * regularQuarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K (u.cast hp) u hm x).re
          : ℂ) := by
  have hξ : K.skewness = 0 := by
    rw [K.skewness_def, K.delta_eq_zero_iff.2 hp]
    simp
  have hE := add_skewness_mul_regularQuarkCorrelator_mul_badProjector hW
    (by simpa only [MomentumEigenstate.val_cast] using hu) hu hn h hbad hD hm x
  have hsum : regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u
      (integrable_quarkLightConeProfile_of_mul_badProjector hp hA hbad) x =
      regularQuarkCorrelator W ρ ψ (A * L.badProjector) f K (u.cast hp) u hbad x +
        conj (regularQuarkCorrelator W ρ ψ (A * L.badProjector) f K (u.cast hp) u hbad x) := by
    rw [← regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime, ← regularQuarkCorrelator_add_spin]
    simp only [hA, ← mul_add, L.badProjector_add_goodProjector, mul_one]
  rw [hξ, Complex.ofReal_zero, add_zero] at hE
  have hc := congrArg conj hE
  simp only [map_mul, Complex.conj_ofReal, map_inv₀, map_ofNat] at hc
  rw [hsum, mul_add, hE, hc, ← mul_add, Complex.add_conj]
  push_cast
  ring

/-- A self-adjoint spin insertion has a real correlator in a forward matrix element between a state
and itself. -/
private theorem ofReal_re_regularQuarkCorrelator (hB : chiralAdjoint A = A)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (u.cast hp) u)) (x : ℝ) :
    ((regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u h x).re : ℂ) =
      regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u h x := by
  rw [← Complex.conj_eq_iff_re, ← regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime]
  simp only [hB]

variable
  (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
    (b + t • K.normalizedLightConeDirection) = W a b)
  (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
    (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
  (hn : L.nMinus = K.normalizedLightConeDirection)
  (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
    (s • K.normalizedLightConeDirection))
include hW hu hn h

/-- The relation with a mass insertion `B = A γ⁺` that is itself self-adjoint. -/
private theorem mul_regularQuarkCorrelator_eq_re_add {B : Module.End ℂ Dirac}
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hAB : A * gammaMatrix L.nMinus = B) (hB : chiralAdjoint B = B)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ B f K (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector hp hA hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ A f K (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ B f K (u.cast hp) u hm x := by
  subst hAB
  rw [mul_regularQuarkCorrelator_eq_re_of_p_eq_pPrime hp hW hu hn h hA hbad hD hm,
    Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul,
    ofReal_re_regularQuarkCorrelator hp hB]

/-- **The equation-of-motion relation for the scalar correlator.** The mass term is the vector
correlator with coefficient `m`. In the normalisation where the scalar correlator is `M e(x)` and
the vector correlator is `f₁(x)`, for a hadron of mass `M`, this reads
`x e(x) = (m/M) f₁(x) + Re Φ_D(x) / M`. -/
theorem mul_regularQuarkCorrelator_gamma_inl_zero_eq
    (hbad : Integrable (quarkLightConeProfile W ρ ψ
      (gamma (Sum.inl 0) * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ (gamma (Sum.inl 0)) f K
      (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (vectorSpinInsertion L.nMinus) f K
      (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0)) f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector hp
          L.chiralAdjoint_gamma_inl_zero_mul_badProjector hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ (gamma (Sum.inl 0)) f K (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ (vectorSpinInsertion L.nMinus) f K (u.cast hp) u hm x :=
  mul_regularQuarkCorrelator_eq_re_add hp hW hu hn h
    L.chiralAdjoint_gamma_inl_zero_mul_badProjector (vectorSpinInsertion_apply _).symm
    (chiralAdjoint_vectorSpinInsertion _) hbad hD hm x

/-- **The equation-of-motion relation for the transverse axial correlator.** For a transverse vector
`t` the mass term is the correlator of the leading-twist structure `iσ^{t+} γ⁵`. In a transversely
polarised nucleon the two correlators are proportional to `g_T(x)` and to the transversity
`h₁(x)`. -/
theorem mul_regularQuarkCorrelator_vectorSpinInsertion_mul_gamma5_eq {t : Lorentz.Vector}
    (ht : t ∈ L.transverse)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion t * gamma5 * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ (vectorSpinInsertion t * gamma5) f K
      (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ
      (Complex.I • (gamma (Sum.inl 0) * sigmaMatrix t L.nMinus * gamma5)) f K
      (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ (vectorSpinInsertion t * gamma5) f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector hp
          (L.chiralAdjoint_vectorSpinInsertion_mul_gamma5_mul_badProjector ht) hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ (vectorSpinInsertion t * gamma5) f K
          (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ
          (Complex.I • (gamma (Sum.inl 0) * sigmaMatrix t L.nMinus * gamma5)) f K
          (u.cast hp) u hm x :=
  mul_regularQuarkCorrelator_eq_re_add hp hW hu hn h
    (L.chiralAdjoint_vectorSpinInsertion_mul_gamma5_mul_badProjector ht)
    (L.vectorSpinInsertion_mul_gamma5_mul_gammaMatrix_nMinus ht)
    (chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5 _ _) hbad hD hm x

/-- **The equation-of-motion relation for the longitudinal tensor correlator.** The mass term is the
correlator of the leading-twist structure `γ⁺γ⁵`. In a longitudinally polarised nucleon the two
correlators are proportional to `h_L(x)` and to the helicity distribution `g₁(x)`. -/
theorem mul_regularQuarkCorrelator_sigmaMatrix_mul_gamma5_eq
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
      sigmaMatrix L.nMinus L.nPlus * gamma5) * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
      sigmaMatrix L.nMinus L.nPlus * gamma5)) f K (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (vectorSpinInsertion L.nMinus * gamma5) f K
      (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
        sigmaMatrix L.nMinus L.nPlus * gamma5)) f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector hp
          L.chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_mul_badProjector
          hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
          sigmaMatrix L.nMinus L.nPlus * gamma5)) f K (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ (vectorSpinInsertion L.nMinus * gamma5) f K
          (u.cast hp) u hm x :=
  mul_regularQuarkCorrelator_eq_re_add hp hW hu hn h
    L.chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_mul_badProjector
    L.I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_mul_gammaMatrix_nMinus
    (chiralAdjoint_vectorSpinInsertion_mul_gamma5 _) hbad hD hm x

end Forward

end EpsilonEridani.Particles.Parton.HigherTwist
