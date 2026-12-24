/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transverse covariance of the quark correlator

A transverse orthogonal transformation acts on both relative transverse momenta while
preserving the momentum fraction and skewness. Given the transformation laws of the quark
field, external states and gauge link, the bilocal transforms by spin congruence, and its
Fourier transform obeys the same law because transverse Lebesgue measure and the Fourier
phase are preserved.

The state action intertwines spacetime translations, so the transformed states carry the
transformed momenta. The field and gauge link can be evaluated in a transformed background.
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
  (A : Module.End ℂ Dirac) (f : Flavor) (L : TMD.LinkPath)
  (R : Transverse ≃ₗᵢ[ℝ] Transverse) (U : H →ₗ[ℂ] H) (S : Module.End ℂ Dirac)

variable (hW : ∀ a b, W' (transverseIsometry R a) (transverseIsometry R b) = W a b)
  (hψ : ∀ a w, ψ' f (transverseIsometry R a) (U w) = QuarkSpinor.endLift S (ψ f a w))

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (hU : ∀ a v, T (Multiplicative.ofAdd (transverseIsometry R a)) (U v) =
    U (T (Multiplicative.ofAdd a) v))
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

include hW hψ in
/-- Transverse isometries preserve the light-front hyperplane and staple direction. The profile
at the transformed transverse separation is therefore the original profile with the congruent
spin insertion. -/
theorem quarkLightFrontProfile_transverseIsometry (z : ℝ × Transverse) :
    quarkLightFrontProfile W' ρ ψ' A f L Λ
        (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (z.1, R z.2) =
      quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u z := by
  simp only [quarkLightFrontProfile_def, MomentumEigenstate.val_mapLorentz]
  convert quarkBilocalOfLinkPath_map ρ A f L U S (transverseIsometry R).toLinearMap hW hψ
    (ofLightFront 0 1 0) Λ
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) v.val u.val using 1
  simp [transverseIsometry_apply]

include hW hψ in
/-- Integrability of the congruent profile implies integrability in the transformed
background and states. -/
theorem integrable_quarkLightFrontProfile_transverseIsometry
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u)) :
    Integrable (quarkLightFrontProfile W' ρ ψ' A f L Λ
        (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)) := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr R.toMeasurableEquiv
  have he : MeasurePreserving (Prod.map (id : ℝ → ℝ) R) volume volume :=
    (MeasurePreserving.id volume).prod R.measurePreserving
  apply (he.integrable_comp_emb e.measurableEmbedding).mp
  convert h using 1
  funext z
  exact quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u z

include hW hψ in
/-- Integrability of all spin projections is preserved by transverse covariance. -/
theorem forall_integrable_quarkLightFrontProfile_transverseIsometry
    (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) :
    ∀ A, Integrable (quarkLightFrontProfile W' ρ ψ' A f L Λ
      (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
      (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)) :=
  fun A => integrable_quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u (h _)

/-- Covariance of the regular quark correlator under transverse isometries, including
light-front parity. The Fourier phase and the integration measure are both preserved. -/
theorem regularQuarkCorrelator_transverseIsometry
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W' ρ ψ' A f L Λ
        (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (integrable_quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u h)
        x (R kT) =
      regularQuarkCorrelator W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u h x kT := by
  rw [regularQuarkCorrelator_def, regularQuarkCorrelator_def, lightFrontFourier_def,
    lightFrontFourier_def]
  congr 1
  let e := (MeasurableEquiv.refl ℝ).prodCongr R.toMeasurableEquiv
  have he : MeasurePreserving (Prod.map (id : ℝ → ℝ) R) volume volume :=
    (MeasurePreserving.id volume).prod R.measurePreserving
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Prod.map_fst, Prod.map_snd, id_eq, plusComponent_smul,
    plusComponent_add, plusComponent_transverseIsometry, LinearIsometryEquiv.inner_map_map]
  have hz := quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u z
  exact congrArg (_ * ·) hz

/-- Transverse covariance holds entrywise for the helicity matrix, with the incoming and
outgoing helicity families transformed by the state action. -/
theorem regularQuarkCorrelatorMatrix_transverseIsometry {ι κ : Type*}
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable
      (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ ψ' A f L Λ
        (fun i => (vs i).mapLorentz (transverseIsometry R)
          (minkowskiProduct_transverseIsometry R) U hU)
        (fun j => (us j).mapLorentz (transverseIsometry R)
          (minkowskiProduct_transverseIsometry R) U hU)
        (fun i j => integrable_quarkLightFrontProfile_transverseIsometry
          ρ A f L R U S hW hψ hU Λ (vs i) (us j) (h i j)) x (R kT) =
      regularQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint S * (A * S)) f L Λ vs us h x kT := by
  ext i j
  simp only [regularQuarkCorrelatorMatrix_apply]
  exact regularQuarkCorrelator_transverseIsometry ρ A f L R U S hW hψ hU Λ (vs i) (us j)
    (h i j) x kT

end EpsilonEridani.Particles.Parton.GTMD
