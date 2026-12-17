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
public import Mathlib.Analysis.Fourier.FourierTransform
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
each fixed momentum fraction and scale. The Fourier transform uses the Bochner integral
convention, which gives zero for nonintegrable profiles.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac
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

private theorem chiralBasis_coord_comp (A : Module.End ℂ Dirac) (i : Fin 4) :
    chiralBasis.coord i ∘ₗ A =
      ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j • chiralBasis.coord j := by
  apply chiralBasis.ext
  intro j
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finsupp.single_apply]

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

private theorem quarkBilocal_endLift (S : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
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

variable (K : OffForwardKinematics 3 M)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)

/-- In a translation-covariant background, shifting both endpoints gives the relative
translation phase of the outgoing and incoming states. -/
theorem quarkBilocal_translate (a b c : Lorentz.Vector)
    (hlink : W (a + c) (b + c) = W a b)
    (hfield : ∀ z w, ψ f (z + c) (T (Multiplicative.ofAdd c) w) = ψ f z w) :
    quarkBilocal W ρ ψ A f a b v.val u.val =
      (conj (Complex.exp (↑⟪K.pPrime, c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪K.p, c⟫ₘ * Complex.I)) *
        quarkBilocal W ρ ψ A f (a + c) (b + c) v.val u.val := by
  have heq : quarkBilocal W ρ ψ A f (a + c) (b + c)
      (T (Multiplicative.ofAdd c) v.val) (T (Multiplicative.ofAdd c) u.val) =
      quarkBilocal W ρ ψ A f a b v.val u.val := by
    simp only [quarkBilocal_def, hlink, hfield]
  rw [v.property c, u.property c] at heq
  rw [← heq]
  simp only [quarkBilocal_def, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Finset.mul_sum, mul_assoc, mul_left_comm]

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

/-- The off-forward quark correlator at momentum fraction `x` for the supplied fields and
straight link at a fixed scale. Evaluate the inverse Fourier transform at `x/(2π)` to use
the phase `exp(i x s)`. -/
def quarkCorrelator (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (quarkLightConeProfile W ρ ψ A f K v u) (x / (2 * Real.pi))

/-- The inverse Fourier characterization of the off-forward quark correlator. -/
theorem quarkCorrelator_def (x : ℝ) :
    quarkCorrelator W ρ ψ A f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ (quarkLightConeProfile W ρ ψ A f K v u) (x / (2 * Real.pi)) :=
  (rfl)

/-- The light-cone correlator uses the symmetric endpoints and the phase `exp(i x s)`. -/
theorem quarkCorrelator_eq_integral (x : ℝ) :
    quarkCorrelator W ρ ψ A f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        quarkLightConeProfile W ρ ψ A f K v u s := by
  rw [quarkCorrelator_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul, Real.inner_apply]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- Rescaling the spin insertion rescales the momentum-space correlator. -/
@[simp]
theorem quarkCorrelator_smul_spin (c : ℂ) (x : ℝ) :
    quarkCorrelator W ρ ψ (c • A) f K v u x = c * quarkCorrelator W ρ ψ A f K v u x := by
  simp only [quarkCorrelator_eq_integral, quarkLightConeProfile_def, quarkBilocal_smul_spin,
    mul_left_comm _ c, integral_const_mul]

/-- Simultaneous gauge transformation of the link and fields preserves the correlator. -/
@[simp]
theorem quarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ) :
    quarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u x = quarkCorrelator W ρ ψ A f K v u x := by
  simp only [quarkCorrelator_eq_integral, quarkLightConeProfile_def, quarkBilocal_gaugeLink_smul]

/-- Exchanging the incoming and outgoing momenta and states and taking the spin adjoint
conjugates the correlator at the same momentum fraction. -/
theorem quarkCorrelator_swap (x : ℝ) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp)) x =
      conj (quarkCorrelator W ρ ψ A f K v u x) := by
  rw [quarkCorrelator_eq_integral, quarkCorrelator_eq_integral, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_conj,
      quarkLightConeProfile_swap, Complex.ofReal_neg, neg_mul, neg_neg]

/-- In light-cone gauge, both endpoints lie on the gauge direction and the link drops out of
the Fourier integrand. -/
theorem quarkCorrelator_eq_integral_of_isAxialGauge (hW : W.IsAxialGauge K.n)
    (x : ℝ) :
    quarkCorrelator W ρ ψ A f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
          QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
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
theorem quarkCorrelator_vector_eq_integral (x : ℝ) :
    quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ,
        Complex.exp (↑(x * ⟪K.n, K.avgMomentum⟫ₘ * z) * Complex.I) *
          quarkBilocal W ρ ψ (vectorSpinInsertion K.n) f (-(z / 2) • K.n) ((z / 2) • K.n)
            v.val u.val := by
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

/-- Exchanging the hadron momenta and states conjugates the vector correlator. -/
theorem quarkCorrelator_vector_swap (x : ℝ) :
    quarkCorrelator W ρ ψ (vectorSpinInsertion K.swap.normalizedLightConeDirection) f K.swap
        (u.cast (by simp)) (v.cast (by simp)) x =
      conj (quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
        f K v u x) := by
  simpa only [K.normalizedLightConeDirection_swap, chiralAdjoint_vectorSpinInsertion] using
    quarkCorrelator_swap W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K v u x

/-- A scalar channel with covariantly transported fields, link, external states and spin
insertion gives a correlator depending on `ξ` and `t` at each fixed `x` and scale.
The spin insertion transforms by inverse congruence with the Dirac spin transformation. -/
theorem quarkCorrelator_factorsThrough_invariants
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
    (x : ℝ) :
    Function.FactorsThrough
      (fun K₀ => quarkCorrelator W ρ ψ (spin K₀) f K₀ (outgoing K₀.pPrime) (incoming K₀.p) x)
      (fun K₀ : OffForwardKinematics 3 M => (K₀.skewness, K₀.tMom)) := by
  intro K₁ K₂ h
  obtain ⟨e, hp, hp', hn⟩ :=
    OffForwardKinematics.exists_isometryEquiv_of_skewness_eq_of_tMom_eq
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨U, S, hlink, hfield, hv, hu, hspin⟩ := hcov K₁ K₂ e hp hp' hn
  simp only [quarkCorrelator_def]
  congr 1
  apply congrArg (fun g : ℝ → ℂ => 𝓕⁻ g (x / (2 * Real.pi)))
  funext s
  rw [quarkLightConeProfile_def, quarkLightConeProfile_def, ← hn, ← map_smul, ← map_smul,
    ← hv, ← hu, hspin]
  symm
  simpa only [quarkBilocal_def, hlink, hfield, LinearMap.comp_apply] using
    quarkBilocal_endLift W ρ ψ (spin K₂) f S.toLinearMap
      (-(s / 2) • K₁.normalizedLightConeDirection) ((s / 2) • K₁.normalizedLightConeDirection)
      (outgoing K₁.pPrime).val (incoming K₁.p).val

end EpsilonEridani.Particles.Parton.GPD
