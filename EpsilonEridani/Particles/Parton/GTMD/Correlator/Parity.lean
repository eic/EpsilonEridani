/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.LightFrontParity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transverse covariance of the quark correlator

Light-front parity is a reflection in the transverse plane, leaving both light-cone components
unchanged. More generally, a transverse orthogonal transformation acts on both relative
transverse momenta while preserving the momentum fraction and skewness. Given the transformation
laws of the quark field, external states and gauge link, the bilocal transforms by spin
congruence, and its Fourier transform obeys the same law because transverse Lebesgue measure
and the Fourier phase are preserved.

The action on states intertwines spacetime translations, so the transformed states carry the
transformed momenta. The field and gauge link can be evaluated in a transformed background.
For a parity-invariant model these are the original field and link. The transformation of the
insertion is derived from the field law rather than imposed on the correlator.

Reference: S. Meissner, A. Metz and M. Schlegel, JHEP 08 (2009) 056, arXiv:0906.5323,
for the discrete-symmetry constraints on generalized parton correlators.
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

/-- The transformation laws of the links and quark fields imply covariance of the bilocal
along any link path, with the staple direction transformed together with its endpoints. -/
theorem quarkBilocalOfLinkPath_map (F : Lorentz.Vector →ₗ[ℝ] Lorentz.Vector)
    (hW : ∀ a b, W' (F a) (F b) = W a b)
    (hψ : ∀ a w, ψ' f (F a) (U w) = QuarkSpinor.endLift S (ψ f a w))
    (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W' ρ ψ' A f L (F n) Λ (F a) (F b) (U v) (U u) =
      quarkBilocalOfLinkPath W ρ ψ (chiralAdjoint S * (A * S)) f L n Λ a b v u := by
  have hLink : W'.pathLink (L.cutoffPath (F n) Λ (F a) (F b)) =
      W.pathLink (L.cutoffPath n Λ a b) := by
    rw [← TMD.LinkPath.map_cutoffPath F L n Λ a b]
    exact W.pathLink_map W' F hW _
  rw [← quarkBilocalOfLinkPath_endLift W ρ ψ A f L S]
  simp only [quarkBilocalOfLinkPath_eq_sum, hLink, hψ, LinearMap.comp_apply]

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
  rw [regularQuarkCorrelator_def, regularQuarkCorrelator_def]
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

/-! ### Light-front parity -/

section Parity

local notation "R[" n "]" => Submodule.reflection ((ℝ ∙ n)ᗮ)
local notation "F[" n "]" => transverseIsometry (R[n])
local notation "S[" n "]" => transverseReflectionSpin n

variable (n : Transverse) (hn : ‖n‖ = 1)
  (hPW : ∀ a b, W' (F[n] a) (F[n] b) = W a b)
  (hPψ : ∀ a w, ψ' f (F[n] a) (U w) = QuarkSpinor.endLift (S[n]) (ψ f a w))
  (hPU : ∀ a w, T (Multiplicative.ofAdd (F[n] a)) (U w) =
    U (T (Multiplicative.ofAdd a) w))

include hn hPW hPψ hPU in
/-- **Light-front parity of the helicity matrix.** Reflection of the two transverse momenta
and transformation of the two hadron helicity families by the parity action on states
conjugates the Dirac projection `Γ` by the spin reflection. The momentum fraction, skewness,
and link path are unchanged. In a parity-invariant model the transformed background
`W', ψ'` is the original one. -/
theorem regularQuarkCorrelatorMatrix_parity {ι κ : Type*}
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
          (by rw [transverseReflectionSpin_congr_gamma_inl_zero_mul hn]; exact h i j))
        (Kinematics.ofMomenta (F[n] p) (F[n] p') (F[n] k)).x
        (Kinematics.ofMomenta (F[n] p) (F[n] p') (F[n] k)).kT =
      regularQuarkCorrelatorMatrix W ρ ψ (gamma (Sum.inl 0) * (S[n] * Γ * S[n])) f L Λ
        vs us h (Kinematics.ofMomenta p p' k).x (Kinematics.ofMomenta p p' k).kT := by
  have hc := transverseReflectionSpin_congr_gamma_inl_zero_mul hn Γ
  have h' (i : ι) (j : κ) : Integrable (quarkLightFrontProfile W ρ ψ
      (chiralAdjoint (S[n]) * ((gamma (Sum.inl 0) * Γ) * S[n])) f L Λ (vs i) (us j)) := by
    rw [hc]
    exact h i j
  rw [Kinematics.ofMomenta_transverseIsometry]
  rw [regularQuarkCorrelatorMatrix_transverseIsometry
    ρ (gamma (Sum.inl 0) * Γ) f L (R[n]) U (S[n]) hPW hPψ hPU Λ vs us h'
    (Kinematics.ofMomenta p p' k).x (Kinematics.ofMomenta p p' k).kT]
  congr 1

end Parity

end EpsilonEridani.Particles.Parton.GTMD
