/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.DiracMatrix
public import EpsilonEridani.Relativity.Fermions.Dirac.LightFrontParity

/-!
# Light-front parity of the quark correlator

Light-front parity is a reflection in the transverse plane, leaving both light-cone components
unchanged. The transverse covariance theorem gives parity of the helicity matrix using the spin
representative of this reflection. In a parity-invariant model the transformed field and gauge
link are the original ones.

For open spin or Dirac indices this is congruence by the self-adjoint spin reflection.
Both laws apply to the forward TMD correlator when the two external momenta coincide.

The light-front parity convention follows C. Lorcé and B. Pasquini, *Structure analysis of the
generalized correlator of quark and gluon for a spin-1/2 target*, JHEP 09 (2013) 138,
[arXiv:1307.4497](https://arxiv.org/abs/1307.4497), §3.2, Eq. (3.25).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {W W' : TMD.GaugeLink Lorentz.Vector G} (ρ : G →* C ≃ₗᵢ[ℂ] C)
  {ψ ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  (f : Flavor) (L : TMD.LinkPath)
  (U : H →ₗ[ℂ] H)

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (Λ : ℝ)

local notation "R[" n "]" => Submodule.reflection ((ℝ ∙ n)ᗮ)
local notation "F[" n "]" => transverseIsometry (R[n])
local notation "S[" n "]" => transverseReflectionSpin n

variable (n : Transverse)
  (hPW : ∀ a b, W' (F[n] a) (F[n] b) = W a b)
  (hPψ : ∀ a w, ψ' f (F[n] a) (U w) = QuarkSpinor.endLift (S[n]) (ψ f a w))
  (hPU : ∀ a w, T (Multiplicative.ofAdd (F[n] a)) (U w) =
    U (T (Multiplicative.ofAdd a) w))

include hPW hPψ hPU in
/-- **Light-front parity of the helicity matrix.** Reflection of the two transverse momenta
and transformation of the two hadron helicity families by the parity action on states
conjugates the Dirac projection `Γ` by the spin reflection. The momentum fraction, skewness,
and link path are unchanged. In a parity-invariant model the transformed background
`W', ψ'` is the original one. -/
theorem regularQuarkCorrelatorMatrix_lightFrontParity {ι κ : Type*}
    (Γ : Module.End ℂ Dirac) (vs : ι → MomentumEigenstate T p')
    (us : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ
      (gamma (Sum.inl 0) * (S[n] * Γ * S[n])) f L Λ (vs i) (us j)))
    (k : Lorentz.Vector) :
    regularQuarkCorrelatorMatrix W' ρ ψ' (gamma (Sum.inl 0) * Γ) f L Λ
        (fun i => (vs i).mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hPU)
        (fun j => (us j).mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hPU)
        (fun i j => integrable_quarkLightFrontProfile_transverseIsometry
          ρ (gamma (Sum.inl 0) * Γ) f L (R[n]) U (S[n]) hPW hPψ hPU Λ (vs i) (us j)
          (by rw [transverseReflectionSpin_congr_gamma_inl_zero_mul n]; exact h i j))
        (Kinematics.ofMomenta (F[n] p) (F[n] p') (F[n] k)).x
        (Kinematics.ofMomenta (F[n] p) (F[n] p') (F[n] k)).kT =
      regularQuarkCorrelatorMatrix W ρ ψ (gamma (Sum.inl 0) * (S[n] * Γ * S[n])) f L Λ
        vs us h (Kinematics.ofMomenta p p' k).x (Kinematics.ofMomenta p p' k).kT := by
  have hc := transverseReflectionSpin_congr_gamma_inl_zero_mul n Γ
  have h' (i : ι) (j : κ) : Integrable (quarkLightFrontProfile W ρ ψ
      (chiralAdjoint (S[n]) * ((gamma (Sum.inl 0) * Γ) * S[n])) f L Λ (vs i) (us j)) := by
    rw [hc]
    exact h i j
  rw [Kinematics.ofMomenta_transverseIsometry]
  rw [regularQuarkCorrelatorMatrix_transverseIsometry
    ρ (gamma (Sum.inl 0) * Γ) f L (R[n]) U (S[n]) hPW hPψ hPU Λ vs us h'
    (Kinematics.ofMomenta p p' k).x (Kinematics.ofMomenta p p' k).kT]
  congr 1

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis

/-- **Light-front parity of the open spin matrix.** Reflecting the transverse momentum and
both external states, with the corresponding transformation of fields and links, acts by
congruence `M ↦ S M S` with the self-adjoint spin representative `S`. The longitudinal
fraction and link path are unchanged. -/
theorem regularQuarkSpinMatrix_lightFrontParity
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)
    (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u))
    (x : ℝ) (kT : Transverse) :
    regularQuarkSpinMatrix W' ρ ψ' f L Λ
        (v.mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hPU)
        (u.mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hPU)
        (forall_integrable_quarkLightFrontProfile_transverseIsometry
          ρ f L (R[n]) U (S[n]) hPW hPψ hPU Λ v u h) x (R[n] kT) =
      mat (S[n]) * regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT * mat (S[n]) := by
  rw [regularQuarkSpinMatrix_transverseIsometry W ρ ψ f L Λ v u h
    (R[n]) U (S[n]) hPW hPψ hPU, chiralAdjoint_transverseReflectionSpin]

/-- **Light-front parity of the open Dirac correlator.** Reflect the transverse momentum
and both external states, with the corresponding transformation of fields and links.
The Dirac matrix transforms by `Φ ↦ S Φ S`, where for a unit transverse normal `n`,
`S = /n γ⁵` is the spin representative of the reflection. The formula holds at the same
longitudinal fraction and path, and relates correlators within a parity-invariant background
when the transformed fields and links equal the original ones. -/
theorem regularQuarkDiracMatrix_lightFrontParity
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)
    (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u))
    (x : ℝ) (kT : Transverse) :
    regularQuarkDiracMatrix W' ρ ψ' f L Λ
        (v.mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hPU)
        (u.mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hPU)
        (forall_integrable_quarkLightFrontProfile_transverseIsometry
          ρ f L (R[n]) U (S[n]) hPW hPψ hPU Λ v u h) x (R[n] kT) =
      mat (S[n]) * regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT * mat (S[n]) := by
  rw [regularQuarkDiracMatrix_transverseIsometry W ρ ψ f L Λ v u h
    (R[n]) U (S[n]) hPW hPψ hPU, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    chiralAdjoint_transverseReflectionSpin, gamma_inl_zero_mul_transverseReflectionSpin_mul]

end EpsilonEridani.Particles.Parton.GTMD
