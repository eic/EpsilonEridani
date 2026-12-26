/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.Basic

/-!
# Transverse covariance of the quark-gluon-quark correlator

An isometry `R` of the transverse plane fixes both light-cone components of a four-vector, and so
fixes the light-cone positions `λ₁ n̂`, `0`, `λ₂ n̂` of the trilocal
`ψ‾(λ₁ n̂) Γ 𝒲 g F^{+i}(0) 𝒲 ψ(λ₂ n̂)`. It acts on the transverse index `i` of the field strength
as on a vector, on the quark fields through a spin endomorphism `S`, and on the external states
through a linear map `U`. For `R` the reflection in a transverse line this is light-front parity,
with `S` the matrix `EpsilonEridani.LightFront.transverseReflectionSpin`.

The colour space `C` of the external-link model also carries whatever the annihilated quark leaves
behind, so the isometry acts on it as well, through a linear isometry `κ`, and on the links through
a compatible group homomorphism `θ`. With the transformation laws of the links, quark fields and
field strength as hypotheses, the trilocal with spin insertion `A` in the transformed background is
the combination `∑ⱼ R_{ij}` of the original trilocals with insertion `S† A S` and transverse
index `j` (`quarkGluonQuarkTrilocal_transverseIsometry`).

For a finite family of states of momentum `p`, such as the two helicity states of a nucleon, the
correlators form a matrix (`regularQuarkGluonQuarkCorrelatorMatrix`). When the isometry maps the
family to itself through a matrix `s`, the helicity matrix obeys

`s† Φⁱ[A] s = ∑ⱼ R_{ij} Φʲ[S† A S]`

at the same momentum fractions
(`conjTranspose_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul`).

## Main definitions

* `HigherTwist.regularQuarkGluonQuarkCorrelatorMatrix`: the correlator as a matrix in the external
  states.

## Main results

* `HigherTwist.quarkGluonQuarkTrilocal_transverseIsometry`: covariance of the trilocal along every
  pair of link paths.
* `HigherTwist.sum_conj_mul_mul_quarkGluonQuarkLightConeProfile`: covariance of the matrix of
  light-cone profiles.
* `HigherTwist.conjTranspose_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul`: covariance of the
  helicity matrix of the correlator.

## References

* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark and gluon
  for a spin-1/2 target*, JHEP 09 (2013) 138, arXiv:1307.4497, §3.2: light-front parity.
* Y. Kanazawa, Y. Koike, A. Metz, D. Pitonyak and M. Schlegel, *Operator constraints for twist-3
  functions and Lorentz invariance properties of twist-3 observables*, Phys. Rev. D **93** (2016)
  054024: the quark-gluon-quark correlators of a nucleon.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (f : Flavor)

/-! ### The helicity matrix -/

section Matrix

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  {ι : Type*} (i : Fin 2) (us : ι → MomentumEigenstate T p)

/-- The forward quark-gluon-quark correlator as a matrix in a family of states of momentum `p`,
the bra labelling the rows and the ket the columns. For the two helicity states of a nucleon this
is its spin dependence. -/
def regularQuarkGluonQuarkCorrelatorMatrix
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (x₁ x₂ : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => regularQuarkGluonQuarkCorrelator W ρ ψ A F f i (us a) (us b) (h a b) x₁ x₂

@[simp]
theorem regularQuarkGluonQuarkCorrelatorMatrix_apply
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (x₁ x₂ : ℝ) (a b : ι) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ a b =
      regularQuarkGluonQuarkCorrelator W ρ ψ A F f i (us a) (us b) (h a b) x₁ x₂ := (rfl)

/-- The helicity matrix is additive in the spin insertion. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_add_spin (A' : Module.End ℂ Dirac)
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (h' : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A' F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (A + A') F f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_add_spin W ρ ψ A F f i (us a) (us b)
          (h a b) A' (h' a b)) x₁ x₂ =
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ +
        regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A' F f i us h' x₁ x₂ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_add_spin W ρ ψ A F f i (us a) (us b) (h a b) A' (h' a b)
    x₁ x₂

/-- Rescaling the spin insertion rescales the helicity matrix. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelatorMatrix_smul_spin (z : ℂ)
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (z • A) F f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ A F f i (us a) (us b)
          (h a b) z) x₁ x₂ =
      z • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_smul_spin W ρ ψ A F f i (us a) (us b) (h a b) z x₁ x₂

end Matrix

/-! ### Transverse isometries -/

variable {W ψ F} {W' : TMD.GaugeLink Lorentz.Vector G}
  {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C}
  (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  (U : H →ₗ[ℂ] H) (S : Module.End ℂ Dirac) (κ : C ≃ₗᵢ[ℂ] C) (θ : G →* G)
  (hρ : ∀ g c, ρ (θ g) (κ c) = κ (ρ g c))
  (hW : ∀ a b, W' (transverseIsometry R a) (transverseIsometry R b) = θ (W a b))
  (hψ : ∀ a w ℓ, ψ' f (transverseIsometry R a) (U w) ℓ = κ (QuarkSpinor.endLift S (ψ f a w) ℓ))

include hρ hW hψ

/-- **Transverse covariance of the trilocal.** The isometry `R` transports the three points and the
direction `n` of the staple legs. The transverse index of the field strength transforms with the
matrix of `R` and the spin insertion by the congruence `A ↦ S† A S`, along every pair of link
paths. -/
theorem quarkGluonQuarkTrilocal_transverseIsometry (L₁ L₂ : TMD.LinkPath) (n : Lorentz.Vector)
    (Λ : ℝ) (a c : Lorentz.Vector) {b : Lorentz.Vector} {i : Fin 2}
    (hF : ∀ x, F' (transverseIsometry R b) i (κ x) =
      κ (∑ j, transverseIsometryMatrix R i j • F b j x)) (v u : H) :
    quarkGluonQuarkTrilocal W' ρ ψ' A F' f L₁ L₂ (transverseIsometry R n) Λ
        (transverseIsometry R a) (transverseIsometry R b) (transverseIsometry R c) i (U v) (U u) =
      ∑ j, transverseIsometryMatrix R i j *
        quarkGluonQuarkTrilocal W ρ ψ (chiralAdjoint S * (A * S)) F f L₁ L₂ n Λ a b c j v u := by
  have hL (L : TMD.LinkPath) (a b : Lorentz.Vector) (x : C) :
      ρ (W'.pathLink (L.cutoffPath (transverseIsometry R n) Λ (transverseIsometry R a)
        (transverseIsometry R b))) (κ x) = κ (ρ (W.pathLink (L.cutoffPath n Λ a b)) x) := by
    rw [← hρ]
    exact congrArg (fun g => ρ g (κ x)) (TMD.LinkPath.pathLink_cutoffPath_map_hom W W'
      (transverseIsometry R).toLinearMap θ hW L n Λ a b)
  -- Collect the sum over `j` in the colour operator, then compare the two backgrounds through `κ`.
  simp only [← quarkGluonQuarkTrilocal_endLift]
  simp only [quarkGluonQuarkTrilocal_def, Fin.sum_univ_two,
    ← GPD.quarkBilocalOfOperator_smul_operator, ← GPD.quarkBilocalOfOperator_add_operator]
  refine GPD.quarkBilocalOfOperator_eq_of_inner_map_map _ A f κ κ.inner_map_map (fun x => ?_)
    (fun k => hψ a v _) (fun k => hψ c u _)
  -- Keep the matrix entries of `R` complex, so that the linear maps commute with them.
  simp [-transverseIsometryMatrix_apply, hL, hF, Fin.sum_univ_two]

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  {ι : Type*} [Fintype ι] {i : Fin 2} {us us' : ι → MomentumEigenstate T p} {s : Matrix ι ι ℂ}
  (hF : ∀ x, F' 0 i (κ x) = κ (∑ j, transverseIsometryMatrix R i j • F 0 j x))
  (hU : ∀ a, U (us a).val = ∑ m, s m a • (us' m).val)

include hF hU

/-- **Transverse covariance of the light-cone profile.** The light-cone positions are fixed by the
isometry. When it maps the states `us` to the combinations of the states `us'` with coefficients
`s`, the matrix of light-cone profiles transforms by congruence with `s`. -/
theorem sum_conj_mul_mul_quarkGluonQuarkLightConeProfile (a b : ι) (l : ℝ × ℝ) :
    ∑ m, ∑ k, conj (s m a) * s k b *
        quarkGluonQuarkLightConeProfile W' ρ ψ' A F' f i (us' m) (us' k) l =
      ∑ j, transverseIsometryMatrix R i j *
        quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint S * (A * S)) F f j (us a) (us b)
          l := by
  have hn : transverseIsometry R (ofLightFront 0 1 0) = ofLightFront 0 1 0 := by
    simp [transverseIsometry_apply]
  have key := quarkGluonQuarkTrilocal_transverseIsometry ρ A f R U S κ θ hρ hW hψ .straight
    .straight (ofLightFront 0 1 0) 0 (l.1 • ofLightFront 0 1 0) (l.2 • ofLightFront 0 1 0)
    (b := 0) (i := i) (by simpa only [map_zero] using hF) (us a).val (us b).val
  simp only [map_smul, map_zero, hn, hU] at key
  simp only [quarkGluonQuarkLightConeProfile_def]
  rw [← key]
  simp only [quarkGluonQuarkTrilocal_def]
  exact (GPD.quarkBilocalOfOperator_sum_smul_sum_smul ψ' A f _ _ _ (fun m => s m a) (fun k => s k b)
    (fun m => (us' m).val) fun k => (us' k).val).symm

/-- **Transverse covariance of the helicity matrix.** Let an isometry `R` of the transverse plane
act on the states through a matrix `s`. The helicity matrix `Φ'` of the correlator in the
transformed background and that of the original one, `Φ`, satisfy
`s† Φ'ⁱ[A] s = ∑ⱼ R_{ij} Φʲ[S† A S]` at the same momentum fractions `x₁` and `x₂`. -/
theorem conjTranspose_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul
    (h' : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W' ρ ψ' A F' f i (us' a) (us' b)))
    (h : ∀ j a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint S * (A * S)) F f
      j (us a) (us b))) (x₁ x₂ : ℝ) :
    sᴴ * regularQuarkGluonQuarkCorrelatorMatrix W' ρ ψ' A F' f i us' h' x₁ x₂ * s =
      ∑ j, transverseIsometryMatrix R i j •
        regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint S * (A * S)) F f j us (h j)
          x₁ x₂ := by
  ext a b
  have key := congrArg (lightConeFourier (plusComponent p * x₁) (plusComponent p * x₂))
    (funext (sum_conj_mul_mul_quarkGluonQuarkLightConeProfile ρ A f R U S κ θ hρ hW hψ hF hU a b))
  rw [lightConeFourier_finsetSum _ _ _ fun m _ => integrable_finsetSum _ fun k _ =>
      (h' m k).const_mul _,
    lightConeFourier_finsetSum _ _ _ fun j _ => (h j a b).const_mul _] at key
  simp only [lightConeFourier_finsetSum _ _ _ fun k _ => (h' _ k).const_mul _,
    lightConeFourier_const_mul] at key
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    regularQuarkGluonQuarkCorrelatorMatrix_apply, regularQuarkGluonQuarkCorrelator_def,
    Complex.star_def, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc _ = (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∑ m, ∑ k, conj (s m a) * s k b *
          lightConeFourier (plusComponent p * x₁) (plusComponent p * x₂)
            (quarkGluonQuarkLightConeProfile W' ρ ψ' A F' f i (us' m) (us' k)) := by
        simp only [Finset.mul_sum]
        exact Fintype.sum_congr _ _ fun m => Fintype.sum_congr _ _ fun k => by ring
    _ = _ := by
        rw [key, Finset.mul_sum]
        exact Fintype.sum_congr _ _ fun j => by ring

end EpsilonEridani.Particles.Parton.HigherTwist
