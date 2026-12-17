/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Physlib.Relativity.Fermions.Dirac.GammaMatrices

/-!
# Straight-link quark light-cone correlators

The bilocal is the matrix element with `Γ W(a,b)` between the Dirac adjoint at `a` and the
quark field at `b`. The field components act on external states and take values in a complex
inner-product space carrying a unitary colour representation. We specify the spin insertion
as the chiral-basis matrix of `γ⁰Γ`, so the inner product on the field values supplies the
conjugation in the Dirac adjoint.
`TMD.GaugeLink` supplies the straight transport from `b` to `a`.

The light-cone separation is `z = λ n̂`, with `P · n̂ = 1`. The two fields are evaluated at
`-z/2` and `z/2` and Fourier transformed with phase `exp(i x λ)` and measure `dλ/(4π)`.
For the vector insertion, `γ⁺ dz⁻` becomes `γ·n̂ dλ`. Rescaling the original direction
leaves this normalized formula invariant. The quark field and the external states are input
data at a fixed scale, with the bra at `p'` and the ket at `p`. The momentum-space formula
applies to integrable bilocal profiles.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion.Dirac
open scoped InnerProductSpace ComplexConjugate Matrix FourierTransform

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → Fin 4 → H →ₗ[ℂ] C)
  (A : Matrix (Fin 4) (Fin 4) ℂ) (f : Flavor)

/-- The flavour-`f` quark bilocal matrix element with straight colour transport, between bra
`v` and ket `u`. The spin matrix `A` represents `γ⁰Γ` in the chiral basis. -/
def quarkBilocal (a b : Lorentz.Vector) (v u : H) : ℂ :=
  ∑ i, ∑ j, A i j * ⟪ψ f a i v, ρ (W a b) (ψ f b j u)⟫_ℂ

theorem quarkBilocal_def (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ∑ j, A i j * ⟪ψ f a i v, ρ (W a b) (ψ f b j u)⟫_ℂ := (rfl)

/-- Rescaling the spin insertion rescales the bilocal matrix element. -/
@[simp]
theorem quarkBilocal_smul (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (c • A) f a b v u = c * quarkBilocal W ρ ψ A f a b v u := by
  simp only [quarkBilocal_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- When the link is the identity the bilocal is the spin-weighted pairing of the fields. -/
theorem quarkBilocal_of_link_eq_one {a b : Lorentz.Vector} (h : W a b = 1) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u = ∑ i, ∑ j, A i j * ⟪ψ f a i v, ψ f b j u⟫_ℂ := by
  simp [quarkBilocal_def, h]

/-- Conjugation exchanges the states and endpoints and takes the adjoint of the spin insertion. -/
theorem quarkBilocal_swap (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ Aᴴ f b a u v = conj (quarkBilocal W ρ ψ A f a b v u) := by
  rw [quarkBilocal_def, quarkBilocal_def, Finset.sum_comm]
  simp only [map_sum, map_mul, Matrix.conjTranspose_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_conj_symm, W.apply_swap_eq_inv a b, map_inv, LinearIsometryEquiv.coe_inv,
    ← LinearIsometryEquiv.inner_map_eq_flip]

/-- Simultaneous gauge transformation of the link and quark fields preserves the bilocal. -/
@[simp]
theorem quarkBilocal_gaugeTransform (Ω : Lorentz.Vector → G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal (Ω • W) ρ
      (fun f z i => (ρ (Ω z)).toLinearEquiv.toLinearMap.comp (ψ f z i)) A f a b v u =
        quarkBilocal W ρ ψ A f a b v u := by
  simp only [quarkBilocal_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, TMD.GaugeLink.smul_apply, map_mul,
    LinearIsometryEquiv.coe_mul, Function.comp_apply, map_inv, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

variable {M : ℝ} (K : OffForwardKinematics 3 M) (v u : H)

/-- The regular momentum-space correlator for the transition with kinematics `K`.
The inverse Fourier transform is evaluated at `x/(2π)` to use the phase `exp(i x s)`.
As for Mathlib's Bochner integral, integrability of the bilocal profile is needed to interpret
the result as a Fourier integral. -/
def quarkCorrelator (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻
    (fun s : ℝ => quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
      ((s / 2) • K.normalizedLightConeDirection) v u) (x / (2 * Real.pi))

/-- The light-cone correlator uses the symmetric endpoints and the phase `exp(i x s)`. -/
theorem quarkCorrelator_eq_integral (x : ℝ) :
    quarkCorrelator W ρ ψ A f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
          ((s / 2) • K.normalizedLightConeDirection) v u := by
  rw [quarkCorrelator, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul, Real.inner_apply]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- In light-cone gauge, both endpoints lie on the gauge direction and the link drops out of
the Fourier integrand. -/
theorem quarkCorrelator_of_isAxialGauge (hW : W.IsAxialGauge K.n) (x : ℝ) :
    quarkCorrelator W ρ ψ A f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        ∑ i, ∑ j, A i j *
          ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) i v,
            ψ f ((s / 2) • K.normalizedLightConeDirection) j u⟫_ℂ := by
  rw [quarkCorrelator_eq_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [quarkBilocal_of_link_eq_one W ρ ψ A f
    (hW.apply_eq_one_of_sub_eq_smul (t := s * ⟪K.n, K.avgMomentum⟫ₘ⁻¹) ?_)]
  rw [K.normalizedLightConeDirection_def, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Simultaneous gauge transformation of the link and fields preserves the correlator. -/
@[simp]
theorem quarkCorrelator_gaugeTransform (Ω : Lorentz.Vector → G) (x : ℝ) :
    quarkCorrelator (Ω • W) ρ
      (fun f z i => (ρ (Ω z)).toLinearEquiv.toLinearMap.comp (ψ f z i)) A f K v u x =
        quarkCorrelator W ρ ψ A f K v u x := by
  simp [quarkCorrelator_eq_integral]

/-- Exchanging the hadrons reverses the skewness and conjugates the momentum-space matrix
element with the adjoint spin insertion. The momentum fraction is unchanged. -/
theorem quarkCorrelator_swap (x : ℝ) :
    quarkCorrelator W ρ ψ Aᴴ f K.swap u v x = conj (quarkCorrelator W ρ ψ A f K v u x) := by
  rw [quarkCorrelator_eq_integral, quarkCorrelator_eq_integral, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [OffForwardKinematics.normalizedLightConeDirection_swap, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_conj, ← quarkBilocal_swap,
      neg_div, neg_neg, Complex.ofReal_neg, neg_mul]

namespace OffForwardKinematics

open Matrix

/-- The chiral-basis matrix of `γ⁰ γ·n̂` for the vector quark correlator. -/
def vectorSpinInsertion : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis
    (gamma (Sum.inl 0) * gammaMatrix K.normalizedLightConeDirection)

theorem vectorSpinInsertion_def :
    K.vectorSpinInsertion = LinearMap.toMatrix chiralBasis chiralBasis
      (gamma (Sum.inl 0) * gammaMatrix K.normalizedLightConeDirection) := (rfl)

/-- Multiplication by `γ⁰` turns the chiral Clifford matrix into a Hermitian block-diagonal
matrix. In particular the vector projection is unchanged by taking the spin adjoint. -/
theorem isHermitian_vectorSpinInsertion : K.vectorSpinInsertion.IsHermitian := by
  have ht : gammaMatrix (basis (Sum.inl 0)) = gamma (Sum.inl 0) := by
    simp [gammaMatrix_basis]
  have h₀ : LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)) =
      (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [← ht, gammaMatrix_toMatrix]
    simp [basis_apply, PauliMatrix.pauliMatrix_inl_zero_eq_one]
  rw [vectorSpinInsertion_def, LinearMap.toMatrix_mul, h₀, gammaMatrix_toMatrix,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp only [zero_mul, one_mul, zero_add, add_zero]
  apply IsHermitian.submatrix
  simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_sum, conjTranspose_smul,
    PauliMatrix.pauliMatrix_selfAdjoint]

@[simp]
theorem vectorSpinInsertion_swap : K.swap.vectorSpinInsertion = K.vectorSpinInsertion := by
  simp [vectorSpinInsertion_def]

end OffForwardKinematics

/-- The vector correlator in the original light-cone coordinate `z^-` along `n`.
The change of variables `s = (n · P) z^-` cancels the inverse momentum in `n̂` against the
Jacobian of the integral. -/
theorem quarkCorrelator_vector_eq_integral (x : ℝ) :
    quarkCorrelator W ρ ψ K.vectorSpinInsertion f K v u x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ,
        Complex.exp (↑(x * ⟪K.n, K.avgMomentum⟫ₘ * z) * Complex.I) *
          quarkBilocal W ρ ψ
            (LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0) * gammaMatrix K.n))
            f (-(z / 2) • K.n) ((z / 2) • K.n) v u := by
  set pPlus := ⟪K.n, K.avgMomentum⟫ₘ with hpPlus
  have hp : 0 < pPlus := K.minkowskiProduct_n_avgMomentum_pos
  rw [quarkCorrelator_eq_integral]
  congr 1
  have hj (g : ℝ → ℂ) : (∫ s, g s) = (pPlus : ℂ) * ∫ z, g (pPlus * z) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp), Complex.real_smul,
      Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_mul]
  rw [hj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hz : pPlus * z / 2 * pPlus⁻¹ = z / 2 := by
    field_simp [hp.ne']
  have hA : K.vectorSpinInsertion =
      ((pPlus : ℂ)⁻¹) • LinearMap.toMatrix chiralBasis chiralBasis
        (gamma (Sum.inl 0) * gammaMatrix K.n) := by
    rw [OffForwardKinematics.vectorSpinInsertion_def,
      OffForwardKinematics.normalizedLightConeDirection_def, map_smul, mul_smul_comm,
      ← Complex.coe_smul, map_smul, Complex.ofReal_inv, ← hpPlus]
  simp only [OffForwardKinematics.normalizedLightConeDirection_def, ← hpPlus, smul_smul,
    neg_mul, hz, hA, quarkBilocal_smul]
  push_cast
  have hpℂ : (pPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  simp only [← mul_assoc]
  rw [mul_right_comm (pPlus : ℂ), mul_inv_cancel₀ hpℂ, one_mul]

/-- In the vector channel, exchanging the initial and final hadrons conjugates the correlator
with the same vector insertion. -/
theorem quarkCorrelator_vector_swap (x : ℝ) :
    quarkCorrelator W ρ ψ K.swap.vectorSpinInsertion f K.swap u v x =
      conj (quarkCorrelator W ρ ψ K.vectorSpinInsertion f K v u x) := by
  have h := quarkCorrelator_swap W ρ ψ K.vectorSpinInsertion f K v u x
  rw [K.isHermitian_vectorSpinInsertion.eq] at h
  simpa only [OffForwardKinematics.vectorSpinInsertion_swap] using h

end EpsilonEridani.Particles.Parton.GPD
