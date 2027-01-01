/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
public import EpsilonEridani.Particles.Parton.GTMD.LeadingTwist
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Space-time reflection of the quark correlator

The antiunitary space-time reflection `z ↦ -z` (the product `PT` of parity and time reversal)
fixes four-momenta and the light-front hyperplane `z⁺ = 0`, and reverses the light-like
direction `ofLightFront 0 1 0` of the staple legs. It therefore exchanges the future- and the
past-pointing staples, which is `TMD.LinkPath.reverse`
(`TMD.LinkPath.cutoffPath_reverse`), and fixes the straight line. This module proves the
resulting transformation law of the unintegrated off-forward quark correlator of
`EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic` between a background (gauge link `W`,
quark field `ψ`) and its reflected background (`W'`, `ψ'`): the correlator with insertion `A` in
the reflected background (`W'`, `ψ'`) along the reversed path, between the reflected external
states, is the complex conjugate of the correlator with insertion `chiralConj A` in the original
background along the original path, at the same momentum fraction and transverse parton momentum.

The reflection is given by transformation laws, not by a field theory. On the external states it
is an antilinear map `Θ` reversing translations, so it keeps the four-momentum
(`MomentumEigenstate.mapAntilinear`). On colour it is a map `κ` with `⟪κ c, κ d⟫ = ⟪d, c⟫`, that
is, antiunitary. The reflected gauge link along `-a → -b` is the image `θ (W a b)` of the original
link under a group homomorphism `θ` compatible with `κ`. The reflected quark field `ψ'` at `-a`
on `Θ w` has, in the chiral basis, the `κ`-images of the chiral components of `ψ` at `a` on `w`.
A spin representative `S` of the reflection enters by composing the reflected field with
`QuarkSpinor.endLift S`, which `GTMD.regularQuarkCorrelatorMatrix_endLift` turns into the
congruent insertion `S† A S`. In this form the spin insertion `A` of the reflected correlator
corresponds to the chirally conjugated insertion `chiralConj A` of the original one.

Combined with hermiticity, `GTMD.regularQuarkCorrelatorMatrix_swap`, the complex conjugation
disappears: the helicity matrix with insertion `A` in the reflected background (`W'`, `ψ'`) along
the reversed path is the transpose of the helicity matrix with insertion
`chiralAdjoint (chiralConj A)`, the chiral transpose of `A`, in the original background along the
original path with the hadrons exchanged
(`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_eq_transpose`).
This is a transformation law between the two backgrounds. For the laws without a spin action it
becomes a linear constraint relating the two staples of a single correlator only when the theory
is reflection-invariant, that is, when `W' = W` and `ψ' = ψ`; no declaration here assumes this.

With the spin matrix `S = γ⁵ γ²` of the space-time reflection
(`EpsilonEridani.spaceTimeReflectionSpin`) acting on the reflected field, the helicity matrix with
insertion `γ⁰ Γ` along the reversed path is the complex conjugate of the original one with
insertion `γ⁰ (S Γ* S)`, for every Dirac structure `Γ`
(`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul`). When `S Γ* S` is a
real multiple `c • Γ`, this is `c` times the complex conjugate of the helicity matrix with the same
insertion (`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul_of_eq_smul`).
The map `Γ ↦ S Γ* S` carries each leading-twist projection `Γ` to `±Γ`
(`spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`), so the sign is `+1` for
`γ⁺` and `-1` for `γ⁺γ⁵` and `iσ^{j+}γ⁵`
(`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_leadingTwistProjections`). In a
reflection-invariant theory, where `W' = W` and the reflected field with the spin action is the
original one, `(QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z) = ψ f z`, this relates
the correlators along the future- and the past-pointing staple, the one along the reversed path
being taken between the `Θ`-reflected hadron states. The sign depends on `Γ` only; whether an
amplitude is even or odd under time reversal further depends on how `Θ` acts on the hadron
states.

## Main results

* `GTMD.quarkBilocalOfLinkPath_spaceTimeReflection`: the bilocal with insertion `A` in the
  reflected background (`W'`, `ψ'`) along the reversed path at the reflected field points is the
  complex conjugate of the original bilocal with insertion `chiralConj A`.
* `GTMD.quarkLightFrontProfile_spaceTimeReflection`: the same for the light-front profile, which
  is evaluated at the reflected separation `-z`.
* `GTMD.regularQuarkCorrelator_spaceTimeReflection`,
  `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection`: the correlator and its helicity matrix
  with insertion `A` in the reflected background (`W'`, `ψ'`) along the reversed path are the
  complex conjugates of those with insertion `chiralConj A` in the original background along the
  original path.
* `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_eq_transpose`: the helicity matrix with
  insertion `A` in the reflected background (`W'`, `ψ'`) along the reversed path is the transpose
  of the hadron-exchanged helicity matrix with insertion `chiralAdjoint (chiralConj A)`, the
  chiral transpose of `A`, in the original background along the original path.
* `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_endLift`: the same as
  `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection` when the reflected field also carries a
  spin action `S`, with insertion `chiralConj (S† A S)`.
* `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul`: with the spin action
  `S = γ⁵ γ²`, the helicity matrix with insertion `γ⁰ Γ` along the reversed path is the complex
  conjugate of the original one with insertion `γ⁰ (S Γ* S)`, for every Dirac structure `Γ`.
* `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul_of_eq_smul`: when
  `S Γ* S = c • Γ` with `c` real, it is `c` times the complex conjugate of the original one with
  the same insertion.
* `GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_leadingTwistProjections`: with the spin
  action `γ⁵ γ²`, the leading-twist helicity matrices along the reversed path, between the
  reflected hadron states, are `+1`, `-1`, `-1`, `-1` times the complex conjugates of the original
  ones for `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵`, `iσ^{t₂+}γ⁵`.

## References

* J. C. Collins, *Leading-twist single-transverse-spin asymmetries: Drell–Yan and deep-inelastic
  scattering*, Phys. Lett. B **536** (2002) 43, arXiv:hep-ph/0204004: time reversal exchanges the
  future- and past-pointing Wilson lines of the transverse-momentum-dependent correlator.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP **08** (2009) 056, arXiv:0906.5323, §2: the hermiticity, parity and
  time-reversal constraints on the generalized correlator.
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
  {κ : C → C} (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ)
  {θ : G →* G} (hρ : ∀ g c, ρ (θ g) (κ c) = κ (ρ g c))
  (hW : ∀ a b, W' (-a) (-b) = θ (W a b))
  {Θ : H →ₗ⋆[ℂ] H}
  (hψ : ∀ a w i, ψ' f (-a) (Θ w) (chiralBasis.coord i) = κ (ψ f a w (chiralBasis.coord i)))

include hκ hρ hW hψ

/-- **Space-time reflection of the bilocal.** Along the reversed link path, between the reflected
states `Θ v`, `Θ u` and at the reflected field points `-a`, `-b`, the bilocal with insertion `A`
in the reflected background is the complex conjugate of the original bilocal with the chirally
conjugated insertion. The staple legs keep their direction `n`; reversing the path is what
reverses them. -/
theorem quarkBilocalOfLinkPath_spaceTimeReflection (n : Lorentz.Vector) (Λ : ℝ)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W' ρ ψ' A f L.reverse n Λ (-a) (-b) (Θ v) (Θ u) =
      conj (quarkBilocalOfLinkPath W ρ ψ (chiralConj A) f L n Λ a b v u) := by
  rw [quarkBilocalOfLinkPath_def, quarkBilocalOfLinkPath_def,
    TMD.LinkPath.pathLink_cutoffPath_reverse_of_map_neg W W' θ hW]
  exact GPD.quarkBilocalOfLink_eq_conj_chiralConj ρ ψ A f κ hκ (hρ _) (hψ a v) (hψ b u)

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (hΘ : ∀ a w, T (Multiplicative.ofAdd a) (Θ w) = Θ (T (Multiplicative.ofAdd (-a)) w))
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

/-- **Space-time reflection of the light-front profile.** The profile with insertion `A` in the
reflected background (`W'`, `ψ'`) along the reversed path between the reflected states, at the
separation `z`, is the complex conjugate of the original profile (in `W`, `ψ`) with the chirally
conjugated insertion at the reflected separation `-z`. -/
theorem quarkLightFrontProfile_spaceTimeReflection (z : ℝ × Transverse) :
    quarkLightFrontProfile W' ρ ψ' A f L.reverse Λ (v.mapAntilinear Θ hΘ)
        (u.mapAntilinear Θ hΘ) z =
      conj (quarkLightFrontProfile W ρ ψ (chiralConj A) f L Λ v u (-z)) := by
  simpa only [quarkLightFrontProfile_def, MomentumEigenstate.val_mapAntilinear, Prod.fst_neg,
    Prod.snd_neg, neg_div, neg_neg, _root_.smul_neg, ofLightFront_zero_left_neg] using
    quarkBilocalOfLinkPath_spaceTimeReflection ρ A f L hκ hρ hW hψ (ofLightFront 0 1 0) Λ
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) (-ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))
      v.val u.val

/-- Space-time reflection preserves integrability of the profile: the profile in the reflected
background (`W'`, `ψ'`) is the complex conjugate of the original one at `-z`. -/
theorem integrable_quarkLightFrontProfile_spaceTimeReflection
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralConj A) f L Λ v u)) :
    Integrable (quarkLightFrontProfile W' ρ ψ' A f L.reverse Λ (v.mapAntilinear Θ hΘ)
      (u.mapAntilinear Θ hΘ)) := by
  have : (volume : Measure (ℝ × Transverse)).IsNegInvariant := TauCeti.isNegInvariant_volume_prod
  exact h.of_eq_conj_neg
    (quarkLightFrontProfile_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ Λ v u)

/-- **Space-time reflection of the correlator.** Along the reversed link path, between the
reflected states, the correlator with insertion `A` in the reflected background (`W'`, `ψ'`) is
the complex conjugate of the original correlator (in `W`, `ψ`) with the chirally conjugated
insertion, at the same momentum fraction `x` and transverse parton momentum `k_T`. -/
theorem regularQuarkCorrelator_spaceTimeReflection
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralConj A) f L Λ v u)) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelator W' ρ ψ' A f L.reverse Λ (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
        (integrable_quarkLightFrontProfile_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ Λ v u h)
        x kT =
      conj (regularQuarkCorrelator W ρ ψ (chiralConj A) f L Λ v u h x kT) :=
  regularQuarkCorrelator_eq_conj_of_profile_eq_conj_neg W ρ ψ _ f L Λ v u h _ rfl
    (Filter.Eventually.of_forall
      (quarkLightFrontProfile_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ Λ v u)) x kT

variable {ι ι' : Type*}

/-- **Space-time reflection of the helicity matrix.** Along the reversed link path, with both
helicity families reflected, the helicity matrix with insertion `A` in the reflected background
(`W'`, `ψ'`) is the entrywise complex conjugate of the original helicity matrix (in `W`, `ψ`) with
the chirally conjugated insertion. -/
theorem regularQuarkCorrelatorMatrix_spaceTimeReflection (vs : ι → MomentumEigenstate T p')
    (us : ι' → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ (chiralConj A) f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ ψ' A f L.reverse Λ (fun i => (vs i).mapAntilinear Θ hΘ)
        (fun j => (us j).mapAntilinear Θ hΘ)
        (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ
          Λ (vs i) (us j) (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ (chiralConj A) f L Λ vs us h x kT).map conj := by
  ext i j
  rw [regularQuarkCorrelatorMatrix_apply, Matrix.map_apply, regularQuarkCorrelatorMatrix_apply]
  exact regularQuarkCorrelator_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ Λ (vs i) (us j)
    (h i j) x kT

/-- **Space-time reflection and hermiticity.** Along the reversed link path, with both helicity
families reflected, the helicity matrix with insertion `A` in the reflected background (`W'`, `ψ'`)
is the transpose of the helicity matrix in the original background (`W`, `ψ`) along the original
path with the hadrons exchanged and the insertion `chiralAdjoint (chiralConj A)`, the chiral
transpose of `A`. Unlike `regularQuarkCorrelatorMatrix_spaceTimeReflection`, this relation
between the two link paths involves no complex conjugation. It constrains a single correlator
only when the theory is reflection-invariant (`W' = W`, `ψ' = ψ`). -/
theorem regularQuarkCorrelatorMatrix_spaceTimeReflection_eq_transpose
    (vs : ι → MomentumEigenstate T p') (us : ι' → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ (chiralConj A) f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ ψ' A f L.reverse Λ (fun i => (vs i).mapAntilinear Θ hΘ)
        (fun j => (us j).mapAntilinear Θ hΘ)
        (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ
          Λ (vs i) (us j) (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint (chiralConj A)) f L Λ us vs
        (fun j i => integrable_quarkLightFrontProfile_swap W ρ ψ _ f L Λ _ _ (h i j)) x kT)ᵀ := by
  rw [regularQuarkCorrelatorMatrix_spaceTimeReflection ρ A f L hκ hρ hW hψ hΘ Λ vs us h x kT,
    regularQuarkCorrelatorMatrix_swap W ρ ψ (chiralConj A) f L Λ vs us h x kT]
  ext i j
  simp [Matrix.conjTranspose_apply]

/-! ### The spin action and the signs of the leading-twist projections -/

variable (S : Module.End ℂ Dirac)

/-- Space-time reflection with a spin action preserves integrability of the profile: the profile
in the reflected background with the spin action `S` on the reflected field is integrable when the
original profile with the insertion `(S† A S)*` is. -/
theorem integrable_quarkLightFrontProfile_spaceTimeReflection_endLift
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralConj (chiralAdjoint S * (A * S))) f L Λ
      v u)) :
    Integrable (quarkLightFrontProfile W' ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ' f z)) A
      f L.reverse Λ (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)) :=
  integrable_quarkLightFrontProfile_endLift W' ρ ψ' A f L.reverse Λ _ _ S
    (integrable_quarkLightFrontProfile_spaceTimeReflection ρ _ f L hκ hρ hW hψ hΘ Λ v u h)

/-- **Space-time reflection of the helicity matrix with a spin action.** When the reflected
quark field carries, besides the complex conjugation `κ` of its chiral components, the spin action
`S`, the helicity matrix with insertion `A` along the reversed path in the reflected background is
the entrywise complex conjugate of the original helicity matrix with insertion `(S† A S)*`. -/
theorem regularQuarkCorrelatorMatrix_spaceTimeReflection_endLift
    (vs : ι → MomentumEigenstate T p') (us : ι' → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ (chiralConj (chiralAdjoint S * (A * S)))
      f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ' f z)) A f
        L.reverse Λ (fun i => (vs i).mapAntilinear Θ hΘ) (fun j => (us j).mapAntilinear Θ hΘ)
        (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection_endLift ρ A f L hκ hρ
          hW hψ hΘ Λ (vs i) (us j) S (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ (chiralConj (chiralAdjoint S * (A * S))) f L Λ vs us h
        x kT).map conj := by
  rw [regularQuarkCorrelatorMatrix_endLift W' ρ ψ' A f L.reverse Λ S _ _
    (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection ρ _ f L hκ hρ hW hψ hΘ Λ
      (vs i) (us j) (h i j))]
  exact regularQuarkCorrelatorMatrix_spaceTimeReflection ρ _ f L hκ hρ hW hψ hΘ Λ vs us h x kT

/-- Space-time reflection with the spin action `γ⁵ γ²` preserves integrability of the profile with
insertion `γ⁰ Γ`: the reflected profile is integrable when the original profile with insertion
`γ⁰ (S Γ* S)` is. -/
theorem integrable_quarkLightFrontProfile_spaceTimeReflection_gamma_inl_zero_mul
    (Γ : Module.End ℂ Dirac)
    (h : Integrable (quarkLightFrontProfile W ρ ψ
      (gamma (Sum.inl 0) * (spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin))
      f L Λ v u)) :
    Integrable (quarkLightFrontProfile W' ρ
      (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
      (gamma (Sum.inl 0) * Γ) f L.reverse Λ (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)) :=
  integrable_quarkLightFrontProfile_spaceTimeReflection_endLift ρ _ f L hκ hρ hW hψ hΘ Λ v u _
    (chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul Γ ▸ h)

/-- **Space-time reflection of the helicity matrix with insertion `γ⁰ Γ`.** Let the reflected
quark field carry the spin matrix `S = γ⁵ γ²` of the space-time reflection
(`EpsilonEridani.spaceTimeReflectionSpin`). For every Dirac structure `Γ`, the helicity matrix
with insertion `γ⁰ Γ` along the reversed link path in the reflected background, between the
reflected states, is the entrywise complex conjugate of the original helicity matrix with insertion
`γ⁰ (S Γ* S)`, at the same momentum fraction and transverse parton momentum. -/
theorem regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul
    (Γ : Module.End ℂ Dirac) (vs : ι → MomentumEigenstate T p') (us : ι' → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ
      (gamma (Sum.inl 0) * (spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin))
      f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ
        (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
        (gamma (Sum.inl 0) * Γ) f L.reverse Λ
        (fun i => (vs i).mapAntilinear Θ hΘ) (fun j => (us j).mapAntilinear Θ hΘ)
        (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection_gamma_inl_zero_mul ρ f L
          hκ hρ hW hψ hΘ Λ (vs i) (us j) Γ (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ
        (gamma (Sum.inl 0) * (spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin))
        f L Λ vs us h x kT).map conj := by
  -- The endLift law has the reflected insertion `(S† γ⁰ Γ S)*`, which is `γ⁰ (S Γ* S)`.
  have hA := chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul Γ
  rw [regularQuarkCorrelatorMatrix_spaceTimeReflection_endLift ρ _ f L hκ hρ hW hψ hΘ Λ _ vs us
    fun i j => hA ▸ h i j, regularQuarkCorrelatorMatrix_congr_spin W ρ ψ _ f L Λ hA.symm vs us h]

omit hκ hρ hW hψ in
/-- If space-time reflection carries a Dirac structure `Γ` to a multiple `c • Γ`, the profile with
the reflected insertion `γ⁰ (S Γ* S)` is integrable when the one with insertion `γ⁰ Γ` is. -/
theorem integrable_quarkLightFrontProfile_spaceTimeReflectionSpin_of_eq_smul
    {Γ : Module.End ℂ Dirac} {c : ℂ}
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (h : Integrable (quarkLightFrontProfile W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u)) :
    Integrable (quarkLightFrontProfile W ρ ψ
      (gamma (Sum.inl 0) * (spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin))
      f L Λ v u) := by
  rw [hΓ, mul_smul_comm]
  exact integrable_quarkLightFrontProfile_smul_spin W ρ ψ _ f L Λ v u h c

/-- **Space-time reflection of a helicity matrix with a sign.** Let the reflected quark field carry
the spin matrix `S = γ⁵ γ²` of the space-time reflection, and let the Dirac structure `Γ` be
carried to a real multiple of itself, `S Γ* S = c • Γ` with `c` real. Then the helicity matrix
with insertion `γ⁰ Γ` along the reversed link path in the reflected background, between the
reflected states, is `c` times the entrywise complex conjugate of the original helicity matrix
with the same insertion. -/
theorem regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul_of_eq_smul
    {Γ : Module.End ℂ Dirac} {c : ℂ}
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (hc : star c = c) (vs : ι → MomentumEigenstate T p') (us : ι' → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ
      (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ
        (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
        (gamma (Sum.inl 0) * Γ) f L.reverse Λ
        (fun i => (vs i).mapAntilinear Θ hΘ) (fun j => (us j).mapAntilinear Θ hΘ)
        (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection_gamma_inl_zero_mul ρ f L
          hκ hρ hW hψ hΘ Λ (vs i) (us j) Γ
          (integrable_quarkLightFrontProfile_spaceTimeReflectionSpin_of_eq_smul ρ f L Λ (vs i)
            (us j) hΓ (h i j))) x kT =
      c • (regularQuarkCorrelatorMatrix W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ vs us h x kT).map
        conj := by
  have h' (i : ι) (j : ι') :=
    integrable_quarkLightFrontProfile_spaceTimeReflectionSpin_of_eq_smul ρ f L Λ (vs i) (us j) hΓ
      (h i j)
  rw [regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul ρ f L hκ hρ hW hψ hΘ Λ Γ
    vs us h']
  -- Replace the reflected insertion `γ⁰ (S Γ* S)` by `c • γ⁰ Γ`, then pull out the real `c`.
  have hA : c • (gamma (Sum.inl 0) * Γ) =
      gamma (Sum.inl 0) * (spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin) := by
    rw [hΓ, mul_smul_comm]
  rw [regularQuarkCorrelatorMatrix_congr_spin W ρ ψ _ f L Λ hA vs us
      fun i j => integrable_quarkLightFrontProfile_smul_spin W ρ ψ _ f L Λ _ _ (h i j) c,
    regularQuarkCorrelatorMatrix_smul_spin W ρ ψ _ f L Λ c vs us h]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply, hc]

/-- **Space-time reflection of the leading-twist helicity matrices.** Let the reflected quark
field carry the spin matrix `S = γ⁵ γ²` of the space-time reflection
(`EpsilonEridani.spaceTimeReflectionSpin`). For each of the leading-twist projections
`Γ = γ⁺, γ⁺γ⁵, iσ^{t₁+}γ⁵, iσ^{t₂+}γ⁵`, the helicity matrix with insertion `γ⁰ Γ` along the
reversed link path in the reflected background, between the reflected hadron states
`(vs i).mapAntilinear Θ hΘ`, `(us j).mapAntilinear Θ hΘ`, is `+1, -1, -1, -1` times the entrywise
complex conjugate of the original helicity matrix between `vs i`, `us j`, at the same momentum
fraction and transverse parton momentum.

In a reflection-invariant theory, where `W' = W` and the reflected field with the spin action is
the original one, `(QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z) = ψ f z`, this
relates the correlators along the future- and the past-pointing staple, between the original and
the `Θ`-reflected hadron states. The sign comes from `Γ` alone; whether an amplitude of the
correlator is even or odd under time reversal follows only once it is combined with the action of
`Θ` on the hadron states. -/
theorem regularQuarkCorrelatorMatrix_spaceTimeReflection_leadingTwistProjections
    (B : LinearMap.BilinForm.LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)
    (t₁ t₂ : Lorentz.Vector) (k : Fin 4)
    (vs : ι → MomentumEigenstate T p') (us : ι' → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ
      (gamma (Sum.inl 0) * leadingTwistProjections B t₁ t₂ k) f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ
        (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
        (gamma (Sum.inl 0) * leadingTwistProjections B t₁ t₂ k) f L.reverse Λ
        (fun i => (vs i).mapAntilinear Θ hΘ) (fun j => (us j).mapAntilinear Θ hΘ)
        (fun i j => integrable_quarkLightFrontProfile_spaceTimeReflection_gamma_inl_zero_mul ρ f L
          hκ hρ hW hψ hΘ Λ (vs i) (us j) _
          (integrable_quarkLightFrontProfile_spaceTimeReflectionSpin_of_eq_smul ρ f L Λ (vs i)
            (us j) (spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul B t₁ t₂ k)
            (h i j))) x kT =
      (![1, -1, -1, -1] k : ℂ) •
        (regularQuarkCorrelatorMatrix W ρ ψ (gamma (Sum.inl 0) * leadingTwistProjections B t₁ t₂ k)
          f L Λ vs us h x kT).map conj :=
  regularQuarkCorrelatorMatrix_spaceTimeReflection_gamma_inl_zero_mul_of_eq_smul ρ f L hκ hρ hW hψ
    hΘ Λ (spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul B t₁ t₂ k)
    (by fin_cases k <;> simp) vs us h x kT

end EpsilonEridani.Particles.Parton.GTMD
