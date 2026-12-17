/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.KinematicOrbit
public import EpsilonEridani.Particles.Parton.QuarkSpinor
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink
public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.RepresentationTheory.Basic

/-!
# Straight-link quark light-cone correlators

The quark field maps external states to colour-valued Dirac spinors, using the
`QuarkSpinor` model. The spin endomorphism represents `γ⁰Γ`, and the Hermitian
pairing supplies the conjugation in the Dirac adjoint. `TMD.GaugeLink` gives the straight
transport from `b` to `a` as an external classical (c-number) link. Where the link is the
identity, as in light-cone gauge along the link direction, the formula reduces to the
link-free quark matrix element used in QCD.

The light-cone separation is `z = s n̂`, with `P · n̂ = 1`. The two fields are evaluated at
`-z/2` and `z/2` and Fourier transformed with phase `exp(i x s)` and measure `ds/(4π)`.
For the vector insertion, `γ⁺ dz⁻` becomes `γ·n̂ ds`. Rescaling the original direction
leaves this normalized formula invariant. The external states belong to the translation
eigenspaces of the outgoing and incoming hadron momenta. For a scalar channel with a
Lorentz-invariant profile, the correlator factors through skewness and momentum transfer at
fixed scale. The momentum-fraction correlator uses Mathlib’s inverse Fourier transform on
tempered distributions when the bilocal profile has a tempered representative. The pointwise
inverse Fourier formula applies to integrable profiles.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac
open scoped InnerProductSpace ComplexConjugate Matrix FourierTransform SchwartzMap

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
  simp [quarkBilocal_def, QuarkSpinor.endLift_apply, chiralBasis_coord_comp, inner_sum,
    inner_smul_right]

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

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence. -/
theorem quarkBilocal_endLift (S : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f a b v u =
      quarkBilocal W ρ ψ (chiralAdjoint S * (A * S)) f a b v u := by
  simp only [quarkBilocal_def, LinearMap.comp_apply, QuarkSpinor.endLift_endLift]
  simp_rw [QuarkSpinor.endLift_apply, chiralBasis_coord_comp S, map_sum, map_smul,
    sum_inner, inner_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [chiralBasis_coord_comp (chiralAdjoint S * (A * S)),
    chiralBasis_coord_comp (A * S), LinearMap.toMatrix_mul, chiralAdjoint_toMatrix,
    Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_smul, inner_sum, inner_smul_right,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, starRingEnd_apply]
  rw [Finset.sum_comm]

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

variable {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- External vectors of four-momentum `p` in the representation `T` of spacetime translations.
Translations by `a` act with phase `exp(i p · a)`. The zero vector is included. -/
abbrev MomentumEigenstate (T : Representation ℂ (Multiplicative Lorentz.Vector) H)
    (p : Lorentz.Vector) :=
  {v : H // ∀ a : Lorentz.Vector,
    T (Multiplicative.ofAdd a) v = Complex.exp (↑⟪p, a⟫ₘ * Complex.I) • v}

/-- Use a momentum eigenstate at an equal momentum. -/
def MomentumEigenstate.cast {p q : Lorentz.Vector} (h : p = q)
    (w : MomentumEigenstate T p) : MomentumEigenstate T q :=
  ⟨w.val, h ▸ w.property⟩

@[simp]
theorem MomentumEigenstate.val_cast {p q : Lorentz.Vector} (h : p = q)
    (w : MomentumEigenstate T p) : (w.cast h).val = w.val := (rfl)

/-- In a translation-covariant background, shifting both endpoints gives the relative
translation phase of the outgoing and incoming states. -/
theorem quarkBilocal_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (a b c : Lorentz.Vector)
    (hlink : W (a + c) (b + c) = W a b)
    (hfield : ∀ z w, ψ f (z + c) (T (Multiplicative.ofAdd c) w) = ψ f z w) :
    quarkBilocal W ρ ψ A f a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocal W ρ ψ A f (a + c) (b + c) v.val u.val := by
  have heq : quarkBilocal W ρ ψ A f (a + c) (b + c)
      (T (Multiplicative.ofAdd c) v.val) (T (Multiplicative.ofAdd c) u.val) =
      quarkBilocal W ρ ψ A f a b v.val u.val := by
    simp only [quarkBilocal_def, hlink, hfield]
  rw [v.property c, u.property c] at heq
  rw [← heq]
  simp only [quarkBilocal_def, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Finset.mul_sum, mul_assoc, mul_left_comm]

variable (K : OffForwardKinematics 3 M)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)

/-- The quark bilocal at symmetric endpoints along the normalized light-cone direction,
between the outgoing state of momentum `p'` and the incoming state of momentum `p`. -/
def quarkLightConeProfile (s : ℝ) : ℂ :=
  quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection) v.val u.val

theorem quarkLightConeProfile_def (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s =
      quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection) v.val u.val := (rfl)

/-- Taking the spin adjoint and exchanging the hadron momenta and states conjugates and
reflects the profile. -/
theorem quarkLightConeProfile_swap (s : ℝ) :
    quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp)) s =
      conj (quarkLightConeProfile W ρ ψ A f K v u (-s)) := by
  simp only [quarkLightConeProfile_def, K.normalizedLightConeDirection_swap, neg_div, neg_neg,
    MomentumEigenstate.val_cast, quarkBilocal_swap]

/-- A tempered distribution represents the light-cone profile by integration against
Schwartz test functions. -/
def RepresentsQuarkLightConeProfile (D : 𝓢'(ℝ, ℂ)) : Prop :=
  ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun s => φ s * quarkLightConeProfile W ρ ψ A f K v u s) ∧
    D φ = ∫ s, φ s * quarkLightConeProfile W ρ ψ A f K v u s

theorem representsQuarkLightConeProfile_iff (D : 𝓢'(ℝ, ℂ)) :
    RepresentsQuarkLightConeProfile W ρ ψ A f K v u D ↔
      ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun s => φ s * quarkLightConeProfile W ρ ψ A f K v u s) ∧
        D φ = ∫ s, φ s * quarkLightConeProfile W ρ ψ A f K v u s := Iff.rfl

/-- An integrable profile is represented by its Mathlib `L¹` tempered distribution. -/
theorem representsQuarkLightConeProfile_of_integrable
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) :
    RepresentsQuarkLightConeProfile W ρ ψ A f K v u
      (Lp.toTemperedDistribution ((memLp_one_iff_integrable.mpr h).toLp _)) := by
  intro φ
  refine ⟨h.mul_of_top_right φ.memLp_top, Lp.toTemperedDistribution_apply _ _ |>.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [(memLp_one_iff_integrable.mpr h).coeFn_toLp] with s hs
  rw [hs, smul_eq_mul]

private def momentumFractionScaling : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))

/-- The off-forward correlator as a tempered distribution in the momentum fraction.
The inverse Fourier transform is pulled back along `x ↦ x/(2π)`. In the pairing with a
test function this rescales its argument by `2π` and supplies the Jacobian `2π`,
leaving the prefactor `1/2` from the original measure `ds/(4π)`. -/
def quarkCorrelator (D : 𝓢'(ℝ, ℂ)) (_hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) :
    𝓢'(ℝ, ℂ) :=
  (2 : ℂ)⁻¹ • PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momentumFractionScaling) (𝓕⁻ D)

private theorem quarkCorrelator_apply_fourierInv (D : 𝓢'(ℝ, ℂ))
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (2 : ℂ)⁻¹ * D (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        momentumFractionScaling φ)) := (rfl)

private theorem fourierInv_momentumFractionScaling (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momentumFractionScaling φ)) s =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [Real.inner_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, momentumFractionScaling, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_mk0, smul_eq_mul]
  let g (x : ℝ) := Complex.exp (↑(x * s) * Complex.I) * φ x
  convert Measure.integral_comp_mul_left g (2 * Real.pi) using 1
  · simp [g, mul_assoc]
  · simp [g]

/-- Pair the off-forward correlator with a Schwartz function of the momentum fraction.
The test function is integrated against the phase `exp(i x s)` before pairing with the
light-cone profile. -/
theorem quarkCorrelator_apply (D : 𝓢'(ℝ, ℂ))
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s,
        (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          quarkLightConeProfile W ρ ψ A f K v u s := by
  rw [quarkCorrelator_apply_fourierInv, (hD _).2]
  simp only [fourierInv_momentumFractionScaling, mul_assoc, integral_const_mul]
  ring

private theorem fourier_apply_momentumFraction (φ : 𝓢(ℝ, ℂ)) (x₀ : ℝ) :
    (𝓕 φ) (x₀ / (2 * Real.pi)) =
      ∫ s : ℝ, φ s * Complex.exp (↑(-(x₀ * s)) * Complex.I) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.inner_apply, smul_eq_mul]
  have hfreq : -2 * Real.pi * (s * (x₀ / (2 * Real.pi))) = -(x₀ * s) := by
    field_simp [Real.pi_ne_zero]
  rw [hfreq, mul_comm]

/-- Every plane-wave profile has a tempered representative, given by a Fourier-transformed
delta scaled by the wave amplitude. -/
theorem representsQuarkLightConeProfile_of_planeWave (c : ℂ) (x₀ : ℝ)
    (hw : ∀ s, quarkLightConeProfile W ρ ψ A f K v u s =
      c * Complex.exp (↑(-(x₀ * s)) * Complex.I)) :
    RepresentsQuarkLightConeProfile W ρ ψ A f K v u
      (c • 𝓕 (TemperedDistribution.delta (x₀ / (2 * Real.pi)))) := by
  intro φ
  have hb : ∀ᵐ s ∂(volume : Measure ℝ), ‖c * Complex.exp (↑(-(x₀ * s)) * Complex.I)‖ ≤ ‖c‖ :=
    Filter.Eventually.of_forall fun s => by simp [Complex.norm_exp]
  refine ⟨?_, ?_⟩
  · simp_rw [hw]
    exact φ.integrable.mul_bdd (by fun_prop) hb
  · -- Evaluate the scalar multiple of the Fourier-transformed delta on the test function.
    change c * (𝓕 φ) (x₀ / (2 * Real.pi)) = _
    simp only [fourier_apply_momentumFraction, ← integral_const_mul, hw, mul_left_comm]

/-- A plane-wave profile with phase `exp(-i x₀ s)` gives a delta at `x₀` with half its
amplitude, by inverse Fourier inversion and the measure `ds/(4π)`. -/
theorem quarkCorrelator_of_planeWave (D : 𝓢'(ℝ, ℂ))
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (c : ℂ) (x₀ : ℝ)
    (hw : ∀ s, quarkLightConeProfile W ρ ψ A f K v u s =
      c * Complex.exp (↑(-(x₀ * s)) * Complex.I)) :
    quarkCorrelator W ρ ψ A f K v u D hD = ((2 : ℂ)⁻¹ * c) • TemperedDistribution.delta x₀ := by
  have he (φ : 𝓢(ℝ, ℂ)) :
      D φ = c * (𝓕 φ) (x₀ / (2 * Real.pi)) := by
    simp only [(hD φ).2, fourier_apply_momentumFraction, hw, ← integral_const_mul,
      mul_left_comm]
  ext φ
  -- Expose the scalar action on delta before applying Fourier inversion to the test function.
  change quarkCorrelator W ρ ψ A f K v u D hD φ = (2 : ℂ)⁻¹ * c * φ x₀
  rw [quarkCorrelator_apply_fourierInv, he, FourierTransform.fourier_fourierInv_eq]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    momentumFractionScaling, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0,
    smul_eq_mul]
  rw [mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity), mul_assoc]

variable (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))

/-- The ordinary function representing the off-forward correlator for an integrable profile.
The inverse Fourier transform at `x/(2π)` uses the phase `exp(i x s)`. -/
def regularQuarkCorrelator (_h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (quarkLightConeProfile W ρ ψ A f K v u) (x / (2 * Real.pi))

/-- The inverse Fourier characterization of the off-forward quark correlator. -/
theorem regularQuarkCorrelator_def (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (quarkLightConeProfile W ρ ψ A f K v u) (x / (2 * Real.pi)) :=
  (rfl)

/-- The light-cone correlator uses the symmetric endpoints and the phase `exp(i x s)`. -/
theorem regularQuarkCorrelator_eq_integral (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        quarkLightConeProfile W ρ ψ A f K v u s := by
  rw [regularQuarkCorrelator_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul, Real.inner_apply]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- On an integrable profile the tempered correlator pairs with test functions by
integrating the ordinary Fourier correlator. -/
theorem quarkCorrelator_eq_integral_regularQuarkCorrelator
    (D : 𝓢'(ℝ, ℂ)) (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      ∫ x, φ x * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := -(2 * Real.pi)⁻¹ • innerₗ ℝ
  have hL (x s : ℝ) : L x s = -(2 * Real.pi)⁻¹ * (x * s) := by
    simp [L, mul_comm x s]
  have hphase (x s : ℝ) : 2 * Real.pi * (-L x s) = x * s := by
    rw [hL]
    field_simp [Real.pi_ne_zero]
  have hLc : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by
    simp_rw [hL]
    fun_prop
  have hφ : Integrable (φ : ℝ → ℂ) := φ.integrable
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
    Real.continuous_fourierChar hLc hφ h
  simp only [VectorFourier.fourierIntegral, Circle.smul_def, Real.fourierChar_apply,
    hphase, LinearMap.flip_apply, smul_eq_mul] at hflip
  rw [quarkCorrelator_apply]
  simpa only [regularQuarkCorrelator_eq_integral, mul_left_comm, integral_const_mul] using
    congrArg (fun z : ℂ => (4 * (Real.pi : ℂ))⁻¹ * z) hflip

/-- Rescaling the spin insertion rescales the light-cone profile. -/
@[simp]
theorem quarkLightConeProfile_smul_spin (c : ℂ) (s : ℝ) :
    quarkLightConeProfile W ρ ψ (c • A) f K v u s =
      c * quarkLightConeProfile W ρ ψ A f K v u s := by
  simp [quarkLightConeProfile_def]

/-- Simultaneous gauge transformation of the link and quark fields preserves the profile. -/
@[simp]
theorem quarkLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (s : ℝ) :
    quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u s = quarkLightConeProfile W ρ ψ A f K v u s := by
  simp [quarkLightConeProfile_def]

/-- Rescaling the spin insertion rescales the tempered correlator. -/
theorem quarkCorrelator_smul_spin (c : ℂ) {D Dc : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hc : RepresentsQuarkLightConeProfile W ρ ψ (c • A) f K v u Dc) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ (c • A) f K v u Dc hc φ =
      c * quarkCorrelator W ρ ψ A f K v u D hD φ := by
  simp only [quarkCorrelator_apply, quarkLightConeProfile_smul_spin,
    mul_left_comm _ c, integral_const_mul]

/-- Simultaneous gauge transformation of the link and quark fields preserves the tempered
correlator from any representatives of the two profiles. -/
theorem quarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) {D DΩ : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hΩ : RepresentsQuarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u DΩ) :
    quarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u DΩ hΩ = quarkCorrelator W ρ ψ A f K v u D hD := by
  ext φ
  simp only [quarkCorrelator_apply, quarkLightConeProfile_gaugeLink_smul]

/-- Swapping the states and taking the spin adjoint conjugates the tempered correlator
paired with the conjugated test function. -/
theorem quarkCorrelator_swap {D Ds : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hDs : RepresentsQuarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) (v.cast (by simp)) Ds) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap
        (u.cast (by simp)) (v.cast (by simp)) Ds hDs φ =
      conj (quarkCorrelator W ρ ψ A f K v u D hD
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) := by
  simp only [quarkCorrelator_apply, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_conj, quarkLightConeProfile_swap, Complex.ofReal_neg, neg_mul,
      neg_neg, Complex.conj_conj]

/-- Rescaling the spin insertion preserves integrability of the profile. -/
theorem integrable_quarkLightConeProfile_smul_spin
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (c : ℂ) :
    Integrable (quarkLightConeProfile W ρ ψ (c • A) f K v u) := by
  convert h.const_mul c using 1
  funext s
  exact quarkLightConeProfile_smul_spin W ρ ψ A f K v u c s

/-- Rescaling the spin insertion rescales the momentum-space correlator. -/
@[simp]
theorem regularQuarkCorrelator_smul_spin (c : ℂ) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (c • A) f K v u
        (integrable_quarkLightConeProfile_smul_spin W ρ ψ A f K v u h c) x =
      c * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simp only [regularQuarkCorrelator_eq_integral, quarkLightConeProfile_smul_spin,
    mul_left_comm _ c, integral_const_mul]

/-- A simultaneous gauge transformation preserves integrability of the profile. -/
theorem integrable_quarkLightConeProfile_gaugeLink_smul
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (Ω : Lorentz.Vector → G) :
    Integrable (quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u) := by
  convert h using 1
  funext s
  exact quarkLightConeProfile_gaugeLink_smul W ρ ψ A f K v u Ω s

/-- Simultaneous gauge transformation of the link and fields preserves the correlator. -/
@[simp]
theorem regularQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ) :
    regularQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u (integrable_quarkLightConeProfile_gaugeLink_smul W ρ ψ A f K v u h Ω) x =
      regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simp only [regularQuarkCorrelator_eq_integral, quarkLightConeProfile_gaugeLink_smul]

/-- The exchanged profile with adjoint spin insertion is integrable. -/
theorem integrable_quarkLightConeProfile_swap
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) :
    Integrable (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) (v.cast (by simp))) := by
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp hNeg
  convert hc using 1
  funext s
  exact quarkLightConeProfile_swap W ρ ψ A f K v u s

/-- Exchanging the incoming and outgoing momenta and states and taking the spin adjoint
conjugates the correlator at the same momentum fraction. -/
theorem regularQuarkCorrelator_swap (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp))
        (integrable_quarkLightConeProfile_swap W ρ ψ A f K v u h) x =
      conj (regularQuarkCorrelator W ρ ψ A f K v u h x) := by
  simp only [regularQuarkCorrelator_eq_integral, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_conj,
      quarkLightConeProfile_swap, Complex.ofReal_neg, neg_mul, neg_neg]

/-- The light-cone profile is the link-free pairing of the fields in light-cone gauge. -/
theorem quarkLightConeProfile_of_isAxialGauge (hW : W.IsAxialGauge K.n) (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s =
      ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
          (chiralBasis.coord i)⟫_ℂ := by
  rw [quarkLightConeProfile_def, quarkBilocal_of_link_eq_one W ρ ψ A f
    (hW.apply_eq_one_of_sub_eq_smul (t := s * ⟪K.n, K.avgMomentum⟫ₘ⁻¹) ?_)]
  rw [K.normalizedLightConeDirection_def, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- In light-cone gauge, the link drops out of the tempered correlator's pairing. -/
theorem quarkCorrelator_apply_of_isAxialGauge (hW : W.IsAxialGauge K.n) {D : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s,
        (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
            QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
              (chiralBasis.coord i)⟫_ℂ := by
  simp only [quarkCorrelator_apply, quarkLightConeProfile_of_isAxialGauge W ρ ψ A f K v u hW]

/-- In light-cone gauge, the link drops out of the regular correlator's Fourier integrand. -/
theorem regularQuarkCorrelator_eq_integral_of_isAxialGauge (hW : W.IsAxialGauge K.n) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
          QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
            (chiralBasis.coord i)⟫_ℂ := by
  simp only [regularQuarkCorrelator_eq_integral,
    quarkLightConeProfile_of_isAxialGauge W ρ ψ A f K v u hW]

/-- The vector correlator in the original light-cone coordinate `z^-` along `n`.
The change of variables `s = (n · P) z^-` cancels the inverse momentum in `n̂` against the
Jacobian of the integral. -/
theorem regularQuarkCorrelator_vector_eq_integral
    (hV : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K v u hV x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ,
        Complex.exp (↑(x * ⟪K.n, K.avgMomentum⟫ₘ * z) * Complex.I) *
          quarkBilocal W ρ ψ (vectorSpinInsertion K.n) f (-(z / 2) • K.n) ((z / 2) • K.n)
            v.val u.val := by
  set pPlus := ⟪K.n, K.avgMomentum⟫ₘ with hpPlus
  have hp : 0 < pPlus := K.minkowskiProduct_n_avgMomentum_pos
  rw [regularQuarkCorrelator_eq_integral]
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

/-- Exchanging the hadron momenta and states conjugates the vector correlator. -/
theorem regularQuarkCorrelator_vector_swap
    (hV : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u))
    (hSwap : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.swap.normalizedLightConeDirection) f K.swap
      (u.cast (by simp)) (v.cast (by simp)))) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.swap.normalizedLightConeDirection) f K.swap
        (u.cast (by simp)) (v.cast (by simp)) hSwap x =
      conj (regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
        f K v u hV x) := by
  simpa only [K.normalizedLightConeDirection_swap, chiralAdjoint_vectorSpinInsertion] using
    regularQuarkCorrelator_swap W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K v u hV x

section Covariance

variable
    (spin : OffForwardKinematics 3 M → Module.End ℂ Dirac)
    (outgoing incoming : (p : Lorentz.Vector) → MomentumEigenstate T p)
    (hcov : ∀ (K₁ K₂ : OffForwardKinematics 3 M)
      (e : (minkowskiProduct (d := 3)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := 3)).toBilinForm.toQuadraticMap),
      e K₁.p = K₂.p → e K₁.pPrime = K₂.pPrime →
      e K₁.normalizedLightConeDirection = K₂.normalizedLightConeDirection →
      ∃ (U : H ≃ₗ[ℂ] H) (S : Dirac ≃ₗ[ℂ] Dirac),
        (∀ a b, W (e a) (e b) = W a b) ∧
        (∀ z w, ψ f (e z) (U w) = QuarkSpinor.endLift S.toLinearMap (ψ f z w)) ∧
        U (outgoing K₁.pPrime).val = (outgoing K₂.pPrime).val ∧
        U (incoming K₁.p).val = (incoming K₂.p).val ∧
        spin K₁ = chiralAdjoint S.toLinearMap * (spin K₂ * S.toLinearMap))

include hcov

/-- At fixed mass and scale, covariantly transported fields, link, external states and spin
insertion give the same light-cone profile at equal skewness and momentum transfer. The
spin insertion transforms by inverse congruence with the Dirac spin transformation. -/
theorem quarkLightConeProfile_factorsThrough_invariants :
    Function.FactorsThrough
      (fun L => quarkLightConeProfile W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p))
      (fun L : OffForwardKinematics 3 M => (L.skewness, L.tMom)) := by
  intro K₁ K₂ h
  obtain ⟨e, hp, hp', hn⟩ :=
    OffForwardKinematics.exists_isometryEquiv_of_skewness_eq_of_tMom_eq
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨U, S, hlink, hfield, hv, hu, hspin⟩ := hcov K₁ K₂ e hp hp' hn
  funext s
  simp only [quarkLightConeProfile_def]
  rw [← hn, ← map_smul, ← map_smul, ← hv, ← hu, hspin]
  symm
  simpa only [quarkBilocal_def, hlink, hfield, LinearMap.comp_apply] using
    quarkBilocal_endLift W ρ ψ (spin K₂) f S.toLinearMap
      (-(s / 2) • K₁.normalizedLightConeDirection) ((s / 2) • K₁.normalizedLightConeDirection)
      (outgoing K₁.pPrime).val (incoming K₁.p).val

/-- The tempered scalar correlator in a covariantly transported channel depends on skewness
and momentum transfer at fixed mass and scale. -/
theorem quarkCorrelator_factorsThrough_invariants
    (D : OffForwardKinematics 3 M → 𝓢'(ℝ, ℂ))
    (hD : ∀ L, RepresentsQuarkLightConeProfile W ρ ψ (spin L) f L
      (outgoing L.pPrime) (incoming L.p) (D L)) :
    Function.FactorsThrough
      (fun L => quarkCorrelator W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p) (D L) (hD L))
      (fun L : OffForwardKinematics 3 M => (L.skewness, L.tMom)) := by
  intro L L' hEq
  have hProfile := quarkLightConeProfile_factorsThrough_invariants W ρ ψ f
    spin outgoing incoming hcov hEq
  ext φ
  simp only [quarkCorrelator_apply, hProfile]

/-- The ordinary scalar correlator in a covariantly transported channel depends on skewness
and momentum transfer at fixed momentum fraction, mass and scale. -/
theorem regularQuarkCorrelator_factorsThrough_invariants
    (hInt : ∀ L : OffForwardKinematics 3 M,
      Integrable (quarkLightConeProfile W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p))) (x : ℝ) :
    Function.FactorsThrough
      (fun L => regularQuarkCorrelator W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p) (hInt L) x)
      (fun K₀ : OffForwardKinematics 3 M => (K₀.skewness, K₀.tMom)) := by
  intro L L' hEq
  have hProfile := quarkLightConeProfile_factorsThrough_invariants W ρ ψ f
    spin outgoing incoming hcov hEq
  simp only [regularQuarkCorrelator_def, hProfile]

end Covariance

end EpsilonEridani.Particles.Parton.GPD
