/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Covariance
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Open-index matrices of the unintegrated quark correlator

The spin matrix has open chiral indices in ket, bra order. Multiplication on the right by
`γ⁰` gives the Dirac matrix, with the Dirac adjoint on the barred field. The Fourier
normalization is `1/(8π³)`, so half the trace with a spin or Dirac insertion recovers the
scalar projected correlator of Meissner, Metz and Schlegel. In the equal-momentum limit
this gives the normalization of `Φ` in Bacchetta et al., where `Φ^[Γ] = (1/2) Tr(Γ Φ)`.

The gauge link follows an explicit path at finite staple cutoff. The construction uses
integrable light-front profiles in the external classical gauge-link model and describes
the unsubtracted correlator prior to rapidity subtraction and renormalisation.

Under a transverse isometry with spin action `S`, the open spin matrix transforms by
`M ↦ S M S†`. This follows from transverse covariance of the scalar projections and
nondegeneracy of the trace pairing. The Dirac matrix transforms with the Dirac adjoint
`γ⁰ S† γ⁰` on its right.

## References

* A. Bacchetta et al., *Semi-inclusive deep inelastic scattering at small transverse momentum*,
  JHEP 02 (2007) 093, §3.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, for the scalar projections.

-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (f : Flavor) (L : TMD.LinkPath)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis
local notation "g₀" => mat (gamma (Sum.inl 0))
local notation "E[" i "," j "]" =>
  chiralBasis.end (i, j)

/-- The quark spin matrix, with entry `i,j` given by the Fourier transform of
`⟨ψ_j(-z/2), W ψ_i(z/2)⟩` between bra `v` and ket `u`, with Fourier normalization `1/(2π)³`.
The matrix equals `Φ γ⁰`, so its diagonal-state form is Hermitian in the chiral basis.
By `forall_integrable_quarkLightFrontProfile_iff`, the integrability hypothesis is equivalent
to integrability of the sixteen elementary chiral spin insertions. -/
def regularQuarkSpinMatrix
    (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u))
    (x : ℝ) (kT : Transverse) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => 2 * regularQuarkCorrelator W ρ ψ E[j,i] f L Λ v u (h _) x kT

variable (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u))

@[simp]
theorem regularQuarkSpinMatrix_apply (x : ℝ) (kT : Transverse) (i j : Fin 4) :
    regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT i j =
      2 * regularQuarkCorrelator W ρ ψ E[j,i] f L Λ v u (h _) x kT := (rfl)

/-- The open-index Dirac quark correlator, with `γ⁰` in the barred spinor and Fourier
normalization `1/(2π)³`. Half the trace with a Dirac insertion gives the scalar projection. -/
def regularQuarkDiracMatrix (x : ℝ) (kT : Transverse) : Matrix (Fin 4) (Fin 4) ℂ :=
  regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT * g₀

theorem regularQuarkDiracMatrix_def (x : ℝ) (kT : Transverse) :
    regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT =
      regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT * g₀ := (rfl)

/-- Right multiplication by `γ⁰` recovers the spin matrix from the Dirac correlator. -/
@[simp↓]
theorem regularQuarkDiracMatrix_mul_gamma_inl_zero (x : ℝ) (kT : Transverse) :
    regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT * g₀ =
      regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT := by
  rw [regularQuarkDiracMatrix_def, mul_assoc, toMatrix_gamma_inl_zero_mul_self, mul_one]

/-- With average external momentum `P = (p + p')/2`, an open spin-matrix entry has Fourier phase
`exp(i (x P⁺ z⁻ - k_T · z_T))` and the color pairing of the corresponding ket and bra
spin components at the two light-front endpoints. -/
theorem regularQuarkSpinMatrix_apply_eq_integral (x : ℝ) (kT : Transverse)
    (i j : Fin 4) :
    regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT i j =
      (8 * (Real.pi : ℂ) ^ 3)⁻¹ * ∫ z : ℝ × Transverse,
        let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
        let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
        Complex.exp (↑(x * plusComponent ((2⁻¹ : ℝ) • (p + p')) * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) *
          ⟪ψ f a v.val (chiralBasis.coord j),
            ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b))
              (ψ f b u.val (chiralBasis.coord i))⟫_ℂ := by
  simp only [regularQuarkSpinMatrix_apply, regularQuarkCorrelator_def,
    quarkCorrelatorFourier_def, lightFrontFourier_def, quarkLightFrontProfile_single, ← mul_assoc]
  ring

/-- Half the trace of the spin matrix with an insertion recovers the scalar correlator. -/
theorem trace_mul_regularQuarkSpinMatrix (A : Module.End ℂ Dirac) (x : ℝ)
    (kT : Transverse) :
    (2 : ℂ)⁻¹ * Matrix.trace (mat A * regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT) =
      regularQuarkCorrelator W ρ ψ A f L Λ v u (h A) x kT := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, regularQuarkSpinMatrix_apply,
    regularQuarkCorrelator_def, quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink]
  rw [quarkCorrelatorFourier_quarkLightFrontProfileOfLink_eq_sum_single ρ ψ A f _ _ _ _ _
    (fun i j _ => by
      simpa only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink] using h E[i,j])]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Half the trace of the full Dirac matrix recovers the projected correlator for every insertion
`Γ`, using the corresponding spin insertion `γ⁰ Γ`. -/
theorem trace_mul_regularQuarkDiracMatrix (Γ : Module.End ℂ Dirac) (x : ℝ)
    (kT : Transverse) :
    (2 : ℂ)⁻¹ * Matrix.trace (mat Γ * regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT) =
      regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u (h _) x kT := by
  rw [regularQuarkDiracMatrix_def, Matrix.trace_mul_cycle', ← mul_assoc, ← LinearMap.toMatrix_mul,
    trace_mul_regularQuarkSpinMatrix]

/-- Swapping the two states gives the Hermitian adjoint of the quark spin matrix. -/
theorem regularQuarkSpinMatrix_swap (x : ℝ) (kT : Transverse) :
    regularQuarkSpinMatrix W ρ ψ f L Λ u v
      (integrable_quarkLightFrontProfile_swap_of_forall W ρ ψ f L Λ v u h) x kT =
      (regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT)ᴴ := by
  have he (i j : Fin 4) : chiralAdjoint E[i,j] = E[j,i] := by
    apply (mat).injective
    simp [Module.Basis.end_apply, Matrix.stdBasis_eq_single, Matrix.conjTranspose_single]
  ext i j
  simp only [regularQuarkSpinMatrix_apply, Matrix.conjTranspose_apply, Complex.star_def]
  have hs := regularQuarkCorrelator_swap W ρ ψ E[i,j] f L Λ v u (h _) x kT
  rw [map_mul, map_ofNat]
  simpa only [he] using congrArg (fun c : ℂ => 2 * c) hs

/-- For equal bra and ket the forward spin matrix is Hermitian. -/
theorem isHermitian_regularQuarkSpinMatrix
    (hv : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v v))
    (x : ℝ) (kT : Transverse) :
    (regularQuarkSpinMatrix W ρ ψ f L Λ v v hv x kT).IsHermitian := by
  exact (regularQuarkSpinMatrix_swap W ρ ψ f L Λ v v hv x kT).symm

/-- Dirac hermiticity for the open-index correlator: swapping the states gives the Hermitian
adjoint conjugated by `γ⁰`. -/
theorem regularQuarkDiracMatrix_swap (x : ℝ) (kT : Transverse) :
    regularQuarkDiracMatrix W ρ ψ f L Λ u v
        (integrable_quarkLightFrontProfile_swap_of_forall W ρ ψ f L Λ v u h) x kT =
      g₀ * (regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT)ᴴ * g₀ := by
  rw [regularQuarkDiracMatrix_def, regularQuarkDiracMatrix_def,
    regularQuarkSpinMatrix_swap W ρ ψ f L Λ v u h x kT]
  simp only [Matrix.conjTranspose_mul, ← Module.End.toMatrix_chiralAdjoint,
    chiralAdjoint_gamma_inl_zero, ← mul_assoc, toMatrix_gamma_inl_zero_mul_self, one_mul]

/-- The complete set of scalar Dirac projections characterizes the open-index correlator. -/
theorem eq_regularQuarkDiracMatrix_iff (M : Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ)
    (kT : Transverse) :
    M = regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT ↔
      ∀ Γ : Module.End ℂ Dirac, (2 : ℂ)⁻¹ * Matrix.trace (mat Γ * M) =
        regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u (h _) x kT := by
  rw [Matrix.ext_iff_trace_mul_left]
  simp_rw [← trace_mul_regularQuarkDiracMatrix W ρ ψ f L Λ v u h]
  simp only [mul_right_inj' (show (2 : ℂ)⁻¹ ≠ 0 by norm_num)]
  exact (mat).surjective.forall

/-- Simultaneous gauge transformation of the link and quark fields preserves the spin matrix. -/
@[simp]
theorem regularQuarkSpinMatrix_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ)
    (kT : Transverse) :
    regularQuarkSpinMatrix (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      f L Λ v u (fun A => integrable_quarkLightFrontProfile_gaugeLink_smul
        W ρ ψ A f L Λ v u (h A) Ω) x kT =
      regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT := by
  ext i j
  simp only [regularQuarkSpinMatrix_apply]
  rw [regularQuarkCorrelator_gaugeLink_smul W ρ ψ _ f L Λ v u (h _) Ω]

/-- The Dirac correlator is gauge invariant under simultaneous transformation of the link
and the quark fields. -/
@[simp]
theorem regularQuarkDiracMatrix_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ)
    (kT : Transverse) :
    regularQuarkDiracMatrix (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      f L Λ v u (fun A => integrable_quarkLightFrontProfile_gaugeLink_smul
        W ρ ψ A f L Λ v u (h A) Ω) x kT =
      regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT := by
  rw [regularQuarkDiracMatrix_def, regularQuarkDiracMatrix_def,
    regularQuarkSpinMatrix_gaugeLink_smul W ρ ψ f L Λ v u h Ω]

section TransverseCovariance

variable {W' : TMD.GaugeLink Lorentz.Vector G}
  {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  (R : Transverse ≃ₗᵢ[ℝ] Transverse) (U : H →ₗ[ℂ] H) (S : Module.End ℂ Dirac)
  (hW : ∀ a b, W' (transverseIsometry R a) (transverseIsometry R b) = W a b)
  (hψ : ∀ a w, ψ' f (transverseIsometry R a) (U w) = QuarkSpinor.endLift S (ψ f a w))
  (hU : ∀ a w, T (Multiplicative.ofAdd (transverseIsometry R a)) (U w) =
    U (T (Multiplicative.ofAdd a) w))

local notation "transport[" w "]" =>
  MomentumEigenstate.mapLorentz w (transverseIsometry R)
    (minkowskiProduct_transverseIsometry R) U hU

/-- The transformed open spin matrix is the congruence by the spin action `S`.
Both external momenta, the states, and the parton transverse momentum are transformed. -/
theorem regularQuarkSpinMatrix_transverseIsometry (x : ℝ) (kT : Transverse) :
    regularQuarkSpinMatrix W' ρ ψ' f L Λ (transport[v]) (transport[u])
        (forall_integrable_quarkLightFrontProfile_transverseIsometry
          ρ f L R U S hW hψ hU Λ v u h) x (R kT) =
      mat S * regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT * mat (chiralAdjoint S) := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro M
  obtain ⟨A, rfl⟩ := (mat).surjective M
  apply (mul_left_cancel₀ (a := (2 : ℂ)⁻¹) (by norm_num))
  rw [trace_mul_regularQuarkSpinMatrix,
    regularQuarkCorrelator_transverseIsometry ρ A f L R U S hW hψ hU Λ v u (h _),
    ← trace_mul_regularQuarkSpinMatrix W ρ ψ f L Λ v u h]
  congr 1
  simp only [LinearMap.toMatrix_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (mat (chiralAdjoint S))]
  simp only [Matrix.mul_assoc]

/-- Transverse covariance of the open Dirac matrix, with `S` acting on the incoming Dirac
index and its Dirac adjoint `γ⁰ S† γ⁰` on the barred index. -/
theorem regularQuarkDiracMatrix_transverseIsometry (x : ℝ) (kT : Transverse) :
    regularQuarkDiracMatrix W' ρ ψ' f L Λ (transport[v]) (transport[u])
        (forall_integrable_quarkLightFrontProfile_transverseIsometry
          ρ f L R U S hW hψ hU Λ v u h) x (R kT) =
      mat S * regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT *
        (g₀ * mat (chiralAdjoint S) * g₀) := by
  rw [regularQuarkDiracMatrix_def,
    regularQuarkSpinMatrix_transverseIsometry W ρ ψ f L Λ v u h R U S hW hψ hU]
  rw [← regularQuarkDiracMatrix_mul_gamma_inl_zero W ρ ψ f L Λ v u h]
  simp only [Matrix.mul_assoc]

end TransverseCovariance

end EpsilonEridani.Particles.Parton.GTMD
