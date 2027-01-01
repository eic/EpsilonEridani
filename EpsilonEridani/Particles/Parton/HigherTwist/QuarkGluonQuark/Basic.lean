/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import EpsilonEridani.Mathematics.MeasureTheory.Group.MeasureExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic
import TauCeti.Analysis.Fourier.FinsetSum

/-!
# The quark-gluon-quark correlator

The twist-three three-parton correlators are forward matrix elements of the trilocal operator

`ψ‾(a) Γ 𝒲[a, b] g F^{+i}(b) 𝒲[b, c] ψ(c)`

with the three points on the light cone, Fourier transformed in the two independent light-cone
separations to give a function of two momentum fractions. This file defines the trilocal, its
light-cone profile and, for an integrable profile, the correlator `F(x₁, x₂)` as an ordinary
function, and proves that hermiticity of the operator relates the correlator to itself with the
two fractions exchanged.

The field-theoretic model is the one of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the
quark field maps external states to colour-valued Dirac spinors (`QuarkSpinor`), the spin
endomorphism `A` represents `γ⁰Γ`, and the gauge links are those of an external classical gauge
link `TMD.GaugeLink` acting on the colour space `C` through `ρ`. The trilocal is the quark bilocal
`GPD.quarkBilocalOfOperator` with the colour operator `𝒲[a, b] g F^{+i}(b) 𝒲[b, c]`, so its
spin linearity, conjugation and gauge laws are those of the bilocal. The field-strength insertion
`g F^{+i}(b)` is a linear operator `F b i` on `C`, standing between the two links; the
transverse index `i` is carried as data, and nothing ties `F` to the link `W`. The two links run
along link paths `L₁` (between `a` and `b`) and `L₂` (between `b` and `c`) of `TMD.LinkPath`,
with staple legs along `n` cut off at light-cone distance `Λ`, so the link path is part of the
definition. When all three points lie
on one line along `n`, as on the light cone, every link path gives the straight link
(`quarkGluonQuarkTrilocal_of_sub_mem_span_singleton`).

The argument order follows the convention that `x₁` is the momentum fraction of the quark field
standing to the left in the operator (`ψ‾`) and `x₂` that of the quark field to the right (`ψ`),
so that the gluon carries `x₁ - x₂`. The fields sit at `a = λ₁ n̂`, `b = 0` and `c = λ₂ n̂` along
the light-like direction `n̂ = ofLightFront 0 1 0`, the phase is `exp(i p⁺ (x₂ λ₂ - x₁ λ₁))`, and
the measure is `dλ₁ dλ₂ / (2π)²`. With the field strength at the origin, hermiticity is an exact
identity, with no appeal to translation covariance of the states. For translation-covariant
fields and links, shifting all three points by `-a` would move the left quark field to the origin
instead, as in much of the literature; that equivalence is not proved here.

The correlators fall into a chiral-even and a chiral-odd family according to whether the spin
insertion `A = γ⁰Γ` commutes or anticommutes with `γ⁵`
(`EpsilonEridani.Relativity.Fermions.Dirac.Chirality`): the vector and axial structures `γ⁺`,
`γ⁺γ⁵` are chiral-even, the scalar and tensor structures `1`, `σ^{+i}` chiral-odd. A chiral-even
correlator only connects quark fields of equal chirality, so it is the sum of the correlators of
the left-handed and of the right-handed projections of the quark fields; a chiral-odd correlator
only connects opposite chiralities, so both of those projected correlators vanish.

## Main definitions

* `HigherTwist.quarkGluonQuarkTrilocal`: the trilocal `⟨v| ψ‾(a) Γ 𝒲 F^{+i}(b) 𝒲 ψ(c) |u⟩`.
* `HigherTwist.quarkGluonQuarkLightConeProfile`: the trilocal at `(λ₁ n̂, 0, λ₂ n̂)`.
* `HigherTwist.lightConeFourier`: the Fourier transform in the two light-cone separations.
* `HigherTwist.regularQuarkGluonQuarkCorrelator`: the correlator `F(x₁, x₂)` of an integrable
  light-cone profile.
* `HigherTwist.regularQuarkGluonQuarkCorrelatorMatrix`: the correlator as a matrix in a family of
  external states, such as the two helicity states of a nucleon.

## Main results

* `HigherTwist.quarkGluonQuarkTrilocal_swap`: **hermiticity** of the trilocal — exchanging the
  states and the two quark points, reversing the order of the links, taking the adjoint spin
  insertion and the adjoint field-strength insertion conjugates the trilocal.
* `HigherTwist.regularQuarkGluonQuarkCorrelator_swap`: hermiticity of the correlator,
  `F_{Γ, F}(x₁, x₂; v, u)‾ = F_{γ⁰Γ†γ⁰, F†}(x₂, x₁; u, v)`.
* `HigherTwist.regularQuarkGluonQuarkCorrelatorMatrix_swap`: hermiticity of the helicity matrix.
* `HigherTwist.regularQuarkGluonQuarkCorrelator_self_im`,
  `HigherTwist.regularQuarkGluonQuarkCorrelator_self_re`: on the diagonal `x₁ = x₂` and for
  equal states and a Hermitian field strength, the correlator is real for a self-adjoint spin
  insertion and purely imaginary for an anti-self-adjoint one.
* `HigherTwist.quarkGluonQuarkTrilocal_leftChiralProjector_add_rightChiralProjector`: projecting
  both quark fields onto the same chirality and summing over chiralities keeps the chiral-even part
  of the spin insertion.
* `HigherTwist.regularQuarkGluonQuarkCorrelator_leftChiralProjector_add_rightChiralProjector`: the
  equal-chirality projections of a correlator add up to the correlator with the chiral-even part
  of the spin insertion.
* `HigherTwist.regularQuarkGluonQuarkCorrelator_eq_leftChiralProjector_add_rightChiralProjector`:
  a chiral-even correlator is the sum of its equal-chirality projections.
* `HigherTwist.regularQuarkGluonQuarkCorrelator_leftChiralProjector_eq_zero`,
  `HigherTwist.regularQuarkGluonQuarkCorrelator_rightChiralProjector_eq_zero`: the equal-chirality
  projections of a chiral-odd correlator vanish, their light-cone profiles being identically zero.
* `HigherTwist.quarkGluonQuarkTrilocal_gaugeLink_smul`,
  `HigherTwist.regularQuarkGluonQuarkCorrelator_gaugeLink_smul`: gauge invariance, with the field
  strength transforming in the adjoint.
* `HigherTwist.quarkGluonQuarkTrilocal_endLift`,
  `HigherTwist.quarkGluonQuarkTrilocal_eq_conj_chiralConj`: spin congruence and the antiunitary
  transformation law of the trilocal, inherited from the bilocal.
* `HigherTwist.quarkGluonQuarkLightConeProfile_endLift`,
  `HigherTwist.regularQuarkGluonQuarkCorrelator_endLift`: spin congruence of the light-cone profile
  and of the correlator.
* `HigherTwist.quarkGluonQuarkTrilocal_eq_lightConeProfile`: at light-cone positions every pair
  of link paths, at every cutoff, gives the light-cone profile.
* `HigherTwist.quarkGluonQuarkTrilocal_straight_eq_quarkBilocal`: with the identity in place of
  the field strength and the middle point on the line through the quark points, the straight-link
  trilocal is the straight-link quark bilocal `GPD.quarkBilocal`.

## References

* A. V. Efremov and O. V. Teryaev, *On spin effects in quantum chromodynamics*, Sov. J. Nucl.
  Phys. **36** (1982) 140, and *QCD asymmetry and polarized hadron structure functions
  measurement*, Phys. Lett. B **150** (1985) 383: the quark-gluon-quark correlator.
* J.-W. Qiu and G. Sterman, *Single transverse spin asymmetries in direct photon production*,
  Nucl. Phys. B **378** (1992) 52: the light-cone quark-gluon-quark correlator.
* D. Boer, P. J. Mulders and F. Pijlman, *Universality of T-odd effects in single spin and
  azimuthal asymmetries*, Nucl. Phys. B **667** (2003) 201: the gauge links of the
  quark-gluon-quark correlators.
* Y. Kanazawa, Y. Koike, A. Metz, D. Pitonyak and M. Schlegel, *Operator constraints for twist-3
  functions and Lorentz invariance properties of twist-3 observables*, Phys. Rev. D **93** (2016)
  054024: the light-cone definition and its hermiticity.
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

/-! ### The trilocal -/

section Trilocal

variable (L₁ L₂ : TMD.LinkPath)

/-- The flavour-`f` quark-gluon-quark trilocal `⟨v| ψ‾(a) Γ 𝒲₁ (g F^{+i}(b)) 𝒲₂ ψ(c) |u⟩`
between bra `v` and ket `u`: the quark bilocal `GPD.quarkBilocalOfOperator` with the colour
operator `𝒲₁ (g F^{+i}(b)) 𝒲₂` between the quark fields. The link `𝒲₁` runs along the link path
`L₁` between `a` and `b` (`L₁.cutoffPath n Λ a b`) and `𝒲₂` along `L₂` between `b` and `c`, with
staple legs along `n` cut off at light-cone distance `Λ`. The colour operator `F b i` is the
field-strength insertion with transverse index `i`, and the spin endomorphism `A` represents
`γ⁰Γ`. -/
def quarkGluonQuarkTrilocal (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2)
    (v u : H) : ℂ :=
  GPD.quarkBilocalOfOperator ψ A f
    ((ρ (W.pathLink (L₁.cutoffPath n Λ a b))).toLinearEquiv.toLinearMap ∘ₗ F b i ∘ₗ
      (ρ (W.pathLink (L₂.cutoffPath n Λ b c))).toLinearEquiv.toLinearMap) a c v u

theorem quarkGluonQuarkTrilocal_def (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector)
    (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u =
      GPD.quarkBilocalOfOperator ψ A f
        ((ρ (W.pathLink (L₁.cutoffPath n Λ a b))).toLinearEquiv.toLinearMap ∘ₗ F b i ∘ₗ
          (ρ (W.pathLink (L₂.cutoffPath n Λ b c))).toLinearEquiv.toLinearMap) a c v u := (rfl)

/-- The trilocal is additive in the spin insertion. -/
@[simp]
theorem quarkGluonQuarkTrilocal_add_spin (A' : Module.End ℂ Dirac) (n : Lorentz.Vector) (Λ : ℝ)
    (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ (A + A') F f L₁ L₂ n Λ a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u +
        quarkGluonQuarkTrilocal W ρ ψ A' F f L₁ L₂ n Λ a b c i v u :=
  GPD.quarkBilocalOfOperator_add_spin ψ A f A' _ a c v u

/-- The trilocal of the zero spin insertion vanishes, along every pair of link paths. -/
@[simp]
theorem quarkGluonQuarkTrilocal_zero_spin (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector)
    (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ 0 F f L₁ L₂ n Λ a b c i v u = 0 := by
  simpa only [quarkGluonQuarkTrilocal_def] using GPD.quarkBilocalOfOperator_zero_spin ψ f _ a c v u

/-- Rescaling the spin insertion rescales the trilocal. -/
@[simp]
theorem quarkGluonQuarkTrilocal_smul_spin (z : ℂ) (n : Lorentz.Vector) (Λ : ℝ)
    (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ (z • A) F f L₁ L₂ n Λ a b c i v u =
      z * quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u :=
  GPD.quarkBilocalOfOperator_smul_spin ψ A f z _ a c v u

/-- The trilocal is additive in the field-strength insertion. -/
@[simp]
theorem quarkGluonQuarkTrilocal_add_fieldStrength (F' : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A (F + F') f L₁ L₂ n Λ a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u +
        quarkGluonQuarkTrilocal W ρ ψ A F' f L₁ L₂ n Λ a b c i v u := by
  simp only [quarkGluonQuarkTrilocal_def, Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add,
    GPD.quarkBilocalOfOperator_add_operator]

/-- Rescaling the field-strength insertion rescales the trilocal. -/
@[simp]
theorem quarkGluonQuarkTrilocal_smul_fieldStrength (z : ℂ) (n : Lorentz.Vector) (Λ : ℝ)
    (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A (z • F) f L₁ L₂ n Λ a b c i v u =
      z * quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u := by
  simp only [quarkGluonQuarkTrilocal_def, Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul,
    GPD.quarkBilocalOfOperator_smul_operator]

/-- **Hermiticity of the trilocal.** Complex conjugation exchanges the states and the two quark
points, traverses each link path in the opposite direction (so `L₂` comes first and `L₁` second),
replaces the field-strength insertion `F b i` by its adjoint `F' b i` and takes the adjoint of the
spin insertion. For a Hermitian insertion take `F' = F`. -/
theorem quarkGluonQuarkTrilocal_swap {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C}
    {b : Lorentz.Vector} {i : Fin 2} (hF : ∀ x y, ⟪F' b i x, y⟫_ℂ = ⟪x, F b i y⟫_ℂ)
    (n : Lorentz.Vector) (Λ : ℝ) (a c : Lorentz.Vector) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ (chiralAdjoint A) F' f L₂ L₁ n Λ c b a i u v =
      conj (quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u) :=
  GPD.quarkBilocalOfOperator_swap ψ A f (fun x y => by
    simp [TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv W _ n Λ b, map_inv,
      LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.inner_map_eq_flip, hF]) a c v u

/-- Acting by the same spin endomorphism `S` on both quark fields transforms the spin insertion by
congruence, `A ↦ S† A S`, along every pair of link paths. -/
theorem quarkGluonQuarkTrilocal_endLift (S : Module.End ℂ Dirac) (n : Lorentz.Vector) (Λ : ℝ)
    (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F f L₁ L₂ n Λ
        a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ (chiralAdjoint S * (A * S)) F f L₁ L₂ n Λ a b c i v u :=
  GPD.quarkBilocalOfOperator_endLift ψ A f S _ a c v u

/-- **Antiunitary transformation of the trilocal.** Suppose the chiral components of the quark
fields `ψ'` (at `a'`, `c'`, on the states `v'`, `u'`) are the images under an antiunitary colour map
`κ` of those of `ψ` (at `a`, `c`, on `v`, `u`), and the links of `W'` along `L₁'`, `L₂'` and the
field strength `F'` act on `κ`-images as the links of `W` along `L₁`, `L₂` and `F` act before `κ`.
Then the trilocal with insertion `A` is the complex conjugate of the trilocal with the chirally
conjugated insertion `chiralConj A`. -/
theorem quarkGluonQuarkTrilocal_eq_conj_chiralConj
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {W' : TMD.GaugeLink Lorentz.Vector G}
    {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} {L₁' L₂' : TMD.LinkPath} (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ) {n n' : Lorentz.Vector} {Λ Λ' : ℝ}
    {a b c a' b' c' : Lorentz.Vector} {i i' : Fin 2} {v u v' u' : H}
    (hU₁ : ∀ x, ρ (W'.pathLink (L₁'.cutoffPath n' Λ' a' b')) (κ x) =
      κ (ρ (W.pathLink (L₁.cutoffPath n Λ a b)) x))
    (hF : ∀ x, F' b' i' (κ x) = κ (F b i x))
    (hU₂ : ∀ x, ρ (W'.pathLink (L₂'.cutoffPath n' Λ' b' c')) (κ x) =
      κ (ρ (W.pathLink (L₂.cutoffPath n Λ b c)) x))
    (hv : ∀ k, ψ' f a' v' (chiralBasis.coord k) = κ (ψ f a v (chiralBasis.coord k)))
    (hu : ∀ k, ψ' f c' u' (chiralBasis.coord k) = κ (ψ f c u (chiralBasis.coord k))) :
    quarkGluonQuarkTrilocal W' ρ ψ' A F' f L₁' L₂' n' Λ' a' b' c' i' v' u' =
      conj (quarkGluonQuarkTrilocal W ρ ψ (chiralConj A) F f L₁ L₂ n Λ a b c i v u) :=
  GPD.quarkBilocalOfOperator_eq_conj_chiralConj ψ A f κ hκ (fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, hU₁, hU₂, hF]) hv hu

/-- **Chirality split of the trilocal.** Projecting both quark fields onto the same chirality and
summing over the two chiralities gives the trilocal with the chiral-even part
`P_L A P_L + P_R A P_R` of the spin insertion, along every pair of link paths. -/
theorem quarkGluonQuarkTrilocal_leftChiralProjector_add_rightChiralProjector (n : Lorentz.Vector)
    (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f L₁ L₂ n Λ a b c i v u +
      quarkGluonQuarkTrilocal W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z)) A F f L₁ L₂ n Λ
        a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ (chiralEvenPart A) F f L₁ L₂ n Λ a b c i v u :=
  by simpa only [quarkGluonQuarkTrilocal_def] using
    GPD.quarkBilocalOfOperator_leftChiralProjector_add_rightChiralProjector ψ A f _ a c v u

/-- **Chiral-odd trilocals connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the trilocal of the left-handed projections of the quark fields vanishes. -/
theorem quarkGluonQuarkTrilocal_leftChiralProjector_eq_zero (hA : gamma5 * A = -(A * gamma5))
    (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
      A F f L₁ L₂ n Λ a b c i v u = 0 :=
  by simpa only [quarkGluonQuarkTrilocal_def] using
    GPD.quarkBilocalOfOperator_leftChiralProjector_eq_zero ψ A f hA _ a c v u

/-- **Chiral-odd trilocals connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the trilocal of the right-handed projections of the quark fields vanishes. -/
theorem quarkGluonQuarkTrilocal_rightChiralProjector_eq_zero (hA : gamma5 * A = -(A * gamma5))
    (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ
      (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z)) A F f L₁ L₂ n Λ
      a b c i v u = 0 :=
  by simpa only [quarkGluonQuarkTrilocal_def] using
    GPD.quarkBilocalOfOperator_rightChiralProjector_eq_zero ψ A f hA _ a c v u

/-- **Gauge invariance of the trilocal.** Gauge transforming the quark fields by `Ω`, the gauge
link by `Ω • W` and the field-strength insertion in the adjoint, `F z i ↦ ρ(Ω z) F z i ρ(Ω z)⁻¹`,
preserves the trilocal along every pair of link paths. -/
@[simp]
theorem quarkGluonQuarkTrilocal_gaugeLink_smul (Ω : Lorentz.Vector → G) (n : Lorentz.Vector)
    (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) f L₁ L₂ n Λ a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u := by
  rw [quarkGluonQuarkTrilocal_def, quarkGluonQuarkTrilocal_def,
    ← GPD.quarkBilocalOfOperator_comp_comp_symm ψ A f (fun z => ρ (Ω z))]
  congr 1
  ext x
  simp [TMD.LinkPath.pathLink_cutoffPath_smul, map_inv, LinearIsometryEquiv.coe_inv]

/-- Along the straight line both links are the straight links `W a b` and `W b c`. -/
theorem quarkGluonQuarkTrilocal_straight (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector)
    (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f .straight .straight n Λ a b c i v u =
      GPD.quarkBilocalOfOperator ψ A f ((ρ (W a b)).toLinearEquiv.toLinearMap ∘ₗ F b i ∘ₗ
        (ρ (W b c)).toLinearEquiv.toLinearMap) a c v u := by
  simp [quarkGluonQuarkTrilocal_def, TMD.GaugeLink.pathLink_cons_cons,
    TMD.GaugeLink.pathLink_singleton]

/-- **At separation along the legs every pair of link paths gives the straight links.** When the
three points are separated along the leg direction `n`, the trilocal does not depend on the link
paths or the cutoff. -/
theorem quarkGluonQuarkTrilocal_of_sub_mem_span_singleton {n a b c : Lorentz.Vector}
    (hab : b - a ∈ ℝ ∙ n) (hbc : c - b ∈ ℝ ∙ n) (Λ : ℝ) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ A F f .straight .straight n Λ a b c i v u := by
  rw [quarkGluonQuarkTrilocal_straight, quarkGluonQuarkTrilocal_def,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₁ hab,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₂ hbc]

/-- With the identity in place of the field strength, the trilocal is the quark bilocal whose link
element is the product of the two links. -/
theorem quarkGluonQuarkTrilocal_eq_quarkBilocalOfLink {b : Lorentz.Vector} {i : Fin 2}
    (h : F b i = 1) (n : Lorentz.Vector) (Λ : ℝ) (a c : Lorentz.Vector) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u =
      GPD.quarkBilocalOfLink ρ ψ A f
        (W.pathLink (L₁.cutoffPath n Λ a b) * W.pathLink (L₂.cutoffPath n Λ b c)) a c v u := by
  rw [quarkGluonQuarkTrilocal_def, GPD.quarkBilocalOfLink_def, h]
  congr 1
  ext x
  simp

/-- With the identity in place of the field strength and the middle point on the line through the
two quark points, the straight-link trilocal is the straight-link quark bilocal. -/
theorem quarkGluonQuarkTrilocal_straight_eq_quarkBilocal {a b c : Lorentz.Vector} {i : Fin 2}
    (h : F b i = 1) (hb : b ∈ line[ℝ, a, c]) (n : Lorentz.Vector) (Λ : ℝ) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f .straight .straight n Λ a b c i v u =
      GPD.quarkBilocal W ρ ψ A f a c v u := by
  rw [quarkGluonQuarkTrilocal_eq_quarkBilocalOfLink W ρ ψ A F f _ _ h, GPD.quarkBilocal_def]
  simp [TMD.GaugeLink.pathLink_cons_cons, TMD.GaugeLink.pathLink_singleton,
    W.apply_mul_apply_of_mem_affineSpan_pair hb]

end Trilocal

/-! ### The light-cone profile and the correlator -/

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  (i : Fin 2) (v u : MomentumEigenstate T p)

/-- The quark-gluon-quark trilocal on the light cone, with the left quark field at `λ₁ n̂`, the
field strength at the origin and the right quark field at `λ₂ n̂`, along the light-like direction
`n̂ = ofLightFront 0 1 0`, joined by straight links. -/
def quarkGluonQuarkLightConeProfile (l : ℝ × ℝ) : ℂ :=
  quarkGluonQuarkTrilocal W ρ ψ A F f .straight .straight (ofLightFront 0 1 0) 0
    (l.1 • ofLightFront 0 1 0) 0 (l.2 • ofLightFront 0 1 0) i v.val u.val

theorem quarkGluonQuarkLightConeProfile_def (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l =
      quarkGluonQuarkTrilocal W ρ ψ A F f .straight .straight (ofLightFront 0 1 0) 0
        (l.1 • ofLightFront 0 1 0) 0 (l.2 • ofLightFront 0 1 0) i v.val u.val := (rfl)

/-- **Every link path gives the light-cone profile.** At light-cone positions the trilocal along
any pair of link paths with legs along `n̂`, such as the future- and past-pointing staples, at any
cutoff, is the straight-link light-cone profile. -/
theorem quarkGluonQuarkTrilocal_eq_lightConeProfile (L₁ L₂ : TMD.LinkPath) (Λ : ℝ) (l : ℝ × ℝ) :
    quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ (ofLightFront 0 1 0) Λ
      (l.1 • ofLightFront 0 1 0) 0 (l.2 • ofLightFront 0 1 0) i v.val u.val =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  rw [quarkGluonQuarkLightConeProfile_def,
    quarkGluonQuarkTrilocal_of_sub_mem_span_singleton W ρ ψ A F f L₁ L₂
      (Submodule.mem_span_singleton.2 ⟨-l.1, by simp⟩)
      (Submodule.mem_span_singleton.2 ⟨l.2, by simp⟩),
    quarkGluonQuarkTrilocal_straight, quarkGluonQuarkTrilocal_straight]

/-- Rescaling the spin insertion rescales the light-cone profile. -/
@[simp]
theorem quarkGluonQuarkLightConeProfile_smul_spin (z : ℂ) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ (z • A) F f i v u l =
      z * quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_smul_spin]

/-- The light-cone profile is additive in the spin insertion. -/
@[simp]
theorem quarkGluonQuarkLightConeProfile_add_spin (A' : Module.End ℂ Dirac) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ (A + A') F f i v u l =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l +
        quarkGluonQuarkLightConeProfile W ρ ψ A' F f i v u l := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_add_spin]

/-- The light-cone profile of the zero spin insertion vanishes. -/
@[simp]
theorem quarkGluonQuarkLightConeProfile_zero_spin (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ 0 F f i v u l = 0 := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_zero_spin]

/-- Acting by the same spin endomorphism `S` on both quark fields transforms the spin insertion of
the light-cone profile by congruence, `A ↦ S† A S`. -/
theorem quarkGluonQuarkLightConeProfile_endLift (S : Module.End ℂ Dirac) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F f i
        v u l =
      quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint S * (A * S)) F f i v u l := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_endLift]

/-- The light-cone profile is additive in the field-strength insertion. -/
@[simp]
theorem quarkGluonQuarkLightConeProfile_add_fieldStrength
    (F' : Lorentz.Vector → Fin 2 → Module.End ℂ C) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ A (F + F') f i v u l =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l +
        quarkGluonQuarkLightConeProfile W ρ ψ A F' f i v u l := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_add_fieldStrength]

/-- Rescaling the field-strength insertion rescales the light-cone profile. -/
@[simp]
theorem quarkGluonQuarkLightConeProfile_smul_fieldStrength (z : ℂ) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ A (z • F) f i v u l =
      z * quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_smul_fieldStrength]

/-- Hermiticity of the light-cone profile: conjugation exchanges the states and the two
light-cone positions, takes the adjoint spin insertion and replaces the field strength `F 0 i` at
the origin by its adjoint `F' 0 i`. -/
theorem quarkGluonQuarkLightConeProfile_swap {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C}
    (hF : ∀ x y, ⟪F' 0 i x, y⟫_ℂ = ⟪x, F 0 i y⟫_ℂ) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint A) F' f i u v l =
      conj (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l.swap) := by
  simp only [quarkGluonQuarkLightConeProfile_def, Prod.fst_swap, Prod.snd_swap]
  exact quarkGluonQuarkTrilocal_swap W ρ ψ A F f .straight .straight hF _ 0 _ _ v.val u.val

/-- Multiplying the two states by phases `ζ₁` and `ζ₂` with `conj ζ₁ * ζ₂ = 1` leaves the
light-cone profile unchanged. -/
theorem quarkGluonQuarkLightConeProfile_eq_of_val_eq_smul {v' u' : MomentumEigenstate T p}
    {ζ₁ ζ₂ : ℂ} (hv : v'.val = ζ₁ • v.val) (hu : u'.val = ζ₂ • u.val) (hζ : conj ζ₁ * ζ₂ = 1)
    (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ A F f i v' u' l =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_def, hv, hu]
  rw [GPD.quarkBilocalOfOperator_smul_bra, GPD.quarkBilocalOfOperator_smul_ket, ← mul_assoc, hζ,
    one_mul]

/-- Gauge invariance of the light-cone profile. -/
@[simp]
theorem quarkGluonQuarkLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) f i v u l =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  rw [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkLightConeProfile_def,
    quarkGluonQuarkTrilocal_gaugeLink_smul]

/-- The bilinear pairing `(l, w) ↦ l₁ w₁ - l₂ w₂` of light-cone separations `l = (λ₁, λ₂)` with
frequencies `w`, which puts the two quark fields at opposite signs in the Fourier phase. -/
def lightConePairing : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) -
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem lightConePairing_apply (l w : ℝ × ℝ) :
    lightConePairing l w = l.1 * w.1 - l.2 * w.2 := (rfl)

/-- The two-variable light-cone Fourier transform of a profile `φ(λ₁, λ₂)` at frequencies `k₁` and
`k₂`: the Fourier integral `VectorFourier.fourierIntegral` for `lightConePairing` at
`(k₁, k₂) / (2π)`, so that the phase is `exp(i (k₂ λ₂ - k₁ λ₁))`
(`lightConeFourier_eq_integral`), with Lebesgue measure on `(λ₁, λ₂)`. -/
def lightConeFourier (k₁ k₂ : ℝ) (φ : ℝ × ℝ → ℂ) : ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar volume lightConePairing φ
    ((2 * Real.pi)⁻¹ • (k₁, k₂))

theorem lightConeFourier_def (k₁ k₂ : ℝ) (φ : ℝ × ℝ → ℂ) :
    lightConeFourier k₁ k₂ φ =
      VectorFourier.fourierIntegral Real.fourierChar volume lightConePairing φ
        ((2 * Real.pi)⁻¹ • (k₁, k₂)) := (rfl)

/-- The light-cone Fourier transform is the integral of the profile against the phase
`exp(i (k₂ λ₂ - k₁ λ₁))`. -/
theorem lightConeFourier_eq_integral (k₁ k₂ : ℝ) (φ : ℝ × ℝ → ℂ) :
    lightConeFourier k₁ k₂ φ =
      ∫ l : ℝ × ℝ, Complex.exp (↑(k₂ * l.2 - k₁ * l.1) * Complex.I) * φ l := by
  rw [lightConeFourier_def, Real.vector_fourierIntegral_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  have hphase : -2 * Real.pi * lightConePairing l ((2 * Real.pi)⁻¹ • (k₁, k₂)) =
      k₂ * l.2 - k₁ * l.1 := by
    simp only [lightConePairing_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  beta_reduce
  rw [hphase, smul_eq_mul]

/-- Multiplying a profile by a constant multiplies its light-cone Fourier transform. -/
theorem lightConeFourier_const_mul (k₁ k₂ : ℝ) (c : ℂ) (φ : ℝ × ℝ → ℂ) :
    lightConeFourier k₁ k₂ (fun l => c * φ l) = c * lightConeFourier k₁ k₂ φ :=
  congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ φ c) _

/-- The light-cone Fourier transform is additive on integrable profiles. -/
theorem lightConeFourier_add (k₁ k₂ : ℝ) {φ φ' : ℝ × ℝ → ℂ} (h : Integrable φ)
    (h' : Integrable φ') :
    lightConeFourier k₁ k₂ (fun l => φ l + φ' l) =
      lightConeFourier k₁ k₂ φ + lightConeFourier k₁ k₂ φ' :=
  congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (by simp only [lightConePairing_apply]; fun_prop) h h') _

/-- The light-cone Fourier transform of a finite sum of integrable profiles is the sum of their
light-cone Fourier transforms. -/
theorem lightConeFourier_finsetSum {ι : Type*} (s : Finset ι) (k₁ k₂ : ℝ) {φ : ι → ℝ × ℝ → ℂ}
    (h : ∀ j ∈ s, Integrable (φ j)) :
    lightConeFourier k₁ k₂ (fun l => ∑ j ∈ s, φ j l) = ∑ j ∈ s, lightConeFourier k₁ k₂ (φ j) := by
  have key := congrFun (VectorFourier.fourierIntegral_finsetSum (L := lightConePairing)
    Real.continuous_fourierChar (by simp only [lightConePairing_apply]; fun_prop) s h)
    ((2 * Real.pi)⁻¹ • (k₁, k₂))
  simpa only [lightConeFourier_def, Finset.sum_fn, Finset.sum_apply] using key

/-- Conjugating a profile and exchanging its two arguments conjugates its light-cone Fourier
transform and exchanges the two frequencies. -/
theorem lightConeFourier_eq_conj_of_eq_conj_swap {φ ψ : ℝ × ℝ → ℂ}
    (h : ∀ l, ψ l = conj (φ l.swap)) (k₁ k₂ : ℝ) :
    lightConeFourier k₂ k₁ ψ = conj (lightConeFourier k₁ k₂ φ) := by
  -- the swap `(λ₁, λ₂) ↦ (λ₂, λ₁)` preserves the product measure `volume = volume.prod volume`
  rw [lightConeFourier_eq_integral, lightConeFourier_eq_integral, ← integral_conj,
    Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  simp only [h, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Prod.fst_swap,
    Prod.snd_swap, Prod.swap_swap]
  congr 2
  push_cast
  ring

/-- Conjugating a profile and reflecting its two arguments through the origin conjugates its
light-cone Fourier transform, at the same frequencies. -/
theorem lightConeFourier_eq_conj_of_eq_conj_neg {φ φ' : ℝ × ℝ → ℂ}
    (h : ∀ l, φ' l = conj (φ (-l))) (k₁ k₂ : ℝ) :
    lightConeFourier k₁ k₂ φ' = conj (lightConeFourier k₁ k₂ φ) := by
  simp only [lightConeFourier_eq_integral, h]
  refine integral_mul_conj_neg fun l => ?_
  simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg,
    Prod.snd_neg]
  congr 1
  push_cast
  ring

variable (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u))

/-- The forward quark-gluon-quark correlator `F(x₁, x₂)` of the states `v` and `u` of momentum `p`,
as an ordinary function for an integrable light-cone profile: the profile Fourier transformed with
phase `exp(i p⁺ (x₂ λ₂ - x₁ λ₁))` and measure `dλ₁ dλ₂ / (2π)²`
(`regularQuarkGluonQuarkCorrelator_eq_integral`). Here `x₁` is the momentum fraction of the left
quark field, `x₂` that of the right quark field, and the gluon carries `x₁ - x₂`. -/
def regularQuarkGluonQuarkCorrelator
    (_h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u)) (x₁ x₂ : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ * lightConeFourier (plusComponent p * x₁) (plusComponent p * x₂)
    (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u)

theorem regularQuarkGluonQuarkCorrelator_def (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * lightConeFourier (plusComponent p * x₁) (plusComponent p * x₂)
        (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u) := (rfl)

/-- The correlator as the Fourier integral of the light-cone profile with phase
`exp(i p⁺ (x₂ λ₂ - x₁ λ₁))` and measure `dλ₁ dλ₂ / (2π)²`. -/
theorem regularQuarkGluonQuarkCorrelator_eq_integral (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : ℝ × ℝ,
        Complex.exp (↑(plusComponent p * (x₂ * l.2 - x₁ * l.1)) * Complex.I) *
          quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  simp only [regularQuarkGluonQuarkCorrelator_def, lightConeFourier_eq_integral, mul_sub, mul_assoc]

/-- **Conjugate correlator of a reflected profile.** If a second light-cone profile, between
states of the same momentum `p`, is at every separation `l` the complex conjugate of the profile of
`v`, `u` at `-l`, then its correlator is the complex conjugate of the correlator of `v`, `u`, at the
same momentum fractions. -/
theorem regularQuarkGluonQuarkCorrelator_eq_conj_of_profile_eq_conj_neg
    {W' : TMD.GaugeLink Lorentz.Vector G} {ρ' : G →* C ≃ₗᵢ[ℂ] C}
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {A' : Module.End ℂ Dirac}
    {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} {f' : Flavor} {i' : Fin 2}
    {v' u' : MomentumEigenstate T p}
    (h' : Integrable (quarkGluonQuarkLightConeProfile W' ρ' ψ' A' F' f' i' v' u'))
    (hP : ∀ l, quarkGluonQuarkLightConeProfile W' ρ' ψ' A' F' f' i' v' u' l =
      conj (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u (-l))) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W' ρ' ψ' A' F' f' i' v' u' h' x₁ x₂ =
      conj (regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂) := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def, map_mul,
    lightConeFourier_eq_conj_of_eq_conj_neg hP]
  simp [map_ofNat, Complex.conj_ofReal]

/-- Correlators with the same light-cone profile are equal, whatever the integrability proofs. -/
theorem regularQuarkGluonQuarkCorrelator_eq_of_profile_eq
    {W' : TMD.GaugeLink Lorentz.Vector G} {ρ' : G →* C ≃ₗᵢ[ℂ] C}
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {A' : Module.End ℂ Dirac}
    {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} {f' : Flavor} {i' : Fin 2}
    {v' u' : MomentumEigenstate T p}
    (h' : Integrable (quarkGluonQuarkLightConeProfile W' ρ' ψ' A' F' f' i' v' u'))
    (hP : ∀ l, quarkGluonQuarkLightConeProfile W' ρ' ψ' A' F' f' i' v' u' l =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W' ρ' ψ' A' F' f' i' v' u' h' x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def, funext hP]

/-- Rescaling the spin insertion preserves integrability of the light-cone profile. -/
theorem integrable_quarkGluonQuarkLightConeProfile_smul_spin
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u)) (z : ℂ) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (z • A) F f i v u) := by
  convert h.const_mul z using 1
  funext l
  exact quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ A F f i v u z l

/-- Rescaling the spin insertion rescales the correlator. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelator_smul_spin (z : ℂ) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (z • A) F f i v u
        (integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ A F f i v u h z) x₁ x₂ =
      z * regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ A F f i v u z),
    lightConeFourier_const_mul, mul_left_comm]

/-- The sum of two integrable light-cone profiles is integrable. -/
theorem integrable_quarkGluonQuarkLightConeProfile_add_spin
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u)) (A' : Module.End ℂ Dirac)
    (h' : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A' F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (A + A') F f i v u) := by
  convert h.add h' using 1
  funext l
  exact quarkGluonQuarkLightConeProfile_add_spin W ρ ψ A F f i v u A' l

/-- The correlator is additive in the spin insertion. -/
theorem regularQuarkGluonQuarkCorrelator_add_spin (A' : Module.End ℂ Dirac)
    (h' : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A' F f i v u)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (A + A') F f i v u
        (integrable_quarkGluonQuarkLightConeProfile_add_spin W ρ ψ A F f i v u h A' h') x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ +
        regularQuarkGluonQuarkCorrelator W ρ ψ A' F f i v u h' x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_add_spin W ρ ψ A F f i v u A'),
    lightConeFourier_add _ _ h h', mul_add]

/-- The light-cone profile is linear in a finite combination of spin insertions. -/
theorem quarkGluonQuarkLightConeProfile_sum_smul_spin {κ : Type*} (s : Finset κ) (z : κ → ℂ)
    (Γ : κ → Module.End ℂ Dirac) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ (∑ k ∈ s, z k • Γ k) F f i v u l =
      ∑ k ∈ s, z k * quarkGluonQuarkLightConeProfile W ρ ψ (Γ k) F f i v u l := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => simp [ih]

/-- The light-cone profile of a finite combination of spin insertions with integrable profiles is
integrable. -/
theorem integrable_quarkGluonQuarkLightConeProfile_sum_smul_spin {κ : Type*} (s : Finset κ)
    (z : κ → ℂ) {Γ : κ → Module.End ℂ Dirac}
    (h : ∀ k ∈ s, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (Γ k) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (∑ k ∈ s, z k • Γ k) F f i v u) := by
  rw [funext (quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f i v u s z Γ)]
  exact integrable_finsetSum _ fun k hk => (h k hk).const_mul _

/-- The correlator is linear in a finite combination of spin insertions. -/
theorem regularQuarkGluonQuarkCorrelator_sum_smul_spin {κ : Type*} (s : Finset κ) (z : κ → ℂ)
    {Γ : κ → Module.End ℂ Dirac}
    (h : ∀ k, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (Γ k) F f i v u)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (∑ k ∈ s, z k • Γ k) F f i v u
        (integrable_quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f i v u s z
          fun k _ => h k) x₁ x₂ =
      ∑ k ∈ s, z k * regularQuarkGluonQuarkCorrelator W ρ ψ (Γ k) F f i v u (h k) x₁ x₂ := by
  simp only [regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f i v u s z Γ),
    lightConeFourier_finsetSum s _ _ fun k _ => (h k).const_mul (z k), lightConeFourier_const_mul,
    Finset.mul_sum, mul_left_comm]

/-- The light-cone profile of the zero spin insertion is integrable, being zero. -/
theorem integrable_quarkGluonQuarkLightConeProfile_zero_spin :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ 0 F f i v u) := by
  rw [funext (quarkGluonQuarkLightConeProfile_zero_spin W ρ ψ F f i v u)]
  exact integrable_zero _ _ _

/-- The correlator of the zero spin insertion vanishes. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelator_zero_spin (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ 0 F f i v u
        (integrable_quarkGluonQuarkLightConeProfile_zero_spin W ρ ψ F f i v u) x₁ x₂ = 0 := by
  rw [regularQuarkGluonQuarkCorrelator_eq_integral,
    funext (quarkGluonQuarkLightConeProfile_zero_spin W ρ ψ F f i v u)]
  simp

/-- Rescaling the field-strength insertion preserves integrability of the light-cone profile. -/
theorem integrable_quarkGluonQuarkLightConeProfile_smul_fieldStrength
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u)) (z : ℂ) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A (z • F) f i v u) := by
  convert h.const_mul z using 1
  funext l
  exact quarkGluonQuarkLightConeProfile_smul_fieldStrength W ρ ψ A F f i v u z l

/-- Rescaling the field-strength insertion rescales the correlator. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelator_smul_fieldStrength (z : ℂ) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ A (z • F) f i v u
        (integrable_quarkGluonQuarkLightConeProfile_smul_fieldStrength W ρ ψ A F f i v u h z)
        x₁ x₂ =
      z * regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_smul_fieldStrength W ρ ψ A F f i v u z),
    lightConeFourier_const_mul, mul_left_comm]

/-- The light-cone profile of a sum of field-strength insertions with integrable profiles is
integrable. -/
theorem integrable_quarkGluonQuarkLightConeProfile_add_fieldStrength
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u))
    (F' : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (h' : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F' f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A (F + F') f i v u) := by
  convert h.add h' using 1
  funext l
  exact quarkGluonQuarkLightConeProfile_add_fieldStrength W ρ ψ A F f i v u F' l

/-- The correlator is additive in the field-strength insertion. -/
theorem regularQuarkGluonQuarkCorrelator_add_fieldStrength
    (F' : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (h' : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F' f i v u)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ A (F + F') f i v u
        (integrable_quarkGluonQuarkLightConeProfile_add_fieldStrength W ρ ψ A F f i v u h F' h')
        x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ +
        regularQuarkGluonQuarkCorrelator W ρ ψ A F' f i v u h' x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_add_fieldStrength W ρ ψ A F f i v u F'),
    lightConeFourier_add _ _ h h', mul_add]

/-- A simultaneous gauge transformation preserves integrability of the light-cone profile. -/
theorem integrable_quarkGluonQuarkLightConeProfile_gaugeLink_smul
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u)) (Ω : Lorentz.Vector → G) :
    Integrable (quarkGluonQuarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) f i v u) := by
  convert h using 1
  funext l
  exact quarkGluonQuarkLightConeProfile_gaugeLink_smul W ρ ψ A F f i v u Ω l

/-- Gauge invariance of the correlator. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) f i v u
        (integrable_quarkGluonQuarkLightConeProfile_gaugeLink_smul W ρ ψ A F f i v u h Ω) x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_gaugeLink_smul W ρ ψ A F f i v u Ω)]

/-- The light-cone profile with the adjoint spin insertion, the adjoint field strength `F' 0 i` at
the origin and exchanged states is integrable. -/
theorem integrable_quarkGluonQuarkLightConeProfile_swap
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u))
    {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} (hF : ∀ x y, ⟪F' 0 i x, y⟫_ℂ = ⟪x, F 0 i y⟫_ℂ) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint A) F' f i u v) := by
  -- the swap `(λ₁, λ₂) ↦ (λ₂, λ₁)` preserves the product measure `volume = volume.prod volume`
  rw [Measure.volume_eq_prod] at h ⊢
  convert Complex.conjCLE.toContinuousLinearMap.integrable_comp h.swap using 1
  funext l
  simpa using quarkGluonQuarkLightConeProfile_swap W ρ ψ A F f i v u hF l

/-- **Hermiticity of the quark-gluon-quark correlator.**
`F_{Γ, F}(x₁, x₂; v, u)‾ = F_{γ⁰Γ†γ⁰, F†}(x₂, x₁; u, v)`: conjugation exchanges the two momentum
fractions and the two states, takes the adjoint spin insertion and replaces the field strength
`F 0 i` at the origin by its adjoint `F' 0 i`. -/
theorem regularQuarkGluonQuarkCorrelator_swap {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C}
    (hF : ∀ x y, ⟪F' 0 i x, y⟫_ℂ = ⟪x, F 0 i y⟫_ℂ) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (chiralAdjoint A) F' f i u v
        (integrable_quarkGluonQuarkLightConeProfile_swap W ρ ψ A F f i v u h hF) x₂ x₁ =
      conj (regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u h x₁ x₂) := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def, map_mul,
    lightConeFourier_eq_conj_of_eq_conj_swap
      (quarkGluonQuarkLightConeProfile_swap W ρ ψ A F f i v u hF)]
  simp [map_ofNat, Complex.conj_ofReal]

/-- On the diagonal `x₁ = x₂` and for equal states, the correlator of a self-adjoint spin insertion
with a Hermitian field strength is real. -/
theorem regularQuarkGluonQuarkCorrelator_self_im (hvv : Integrable
    (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v v)) (hA : chiralAdjoint A = A)
    (hF : (F 0 i).IsSymmetric) (x : ℝ) :
    (regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v v hvv x x).im = 0 := by
  have hs := regularQuarkGluonQuarkCorrelator_swap W ρ ψ A F f i v v hvv (F' := F) hF x x
  simp only [hA] at hs
  exact Complex.conj_eq_iff_im.1 hs.symm

/-- On the diagonal `x₁ = x₂` and for equal states, the correlator of an anti-self-adjoint spin
insertion with a Hermitian field strength is purely imaginary. -/
theorem regularQuarkGluonQuarkCorrelator_self_re (hvv : Integrable
    (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v v)) (hA : chiralAdjoint A = -A)
    (hF : (F 0 i).IsSymmetric) (x : ℝ) :
    (regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v v hvv x x).re = 0 := by
  have hs := regularQuarkGluonQuarkCorrelator_swap W ρ ψ A F f i v v hvv (F' := F) hF x x
  simp only [hA, ← neg_one_smul ℂ A,
    regularQuarkGluonQuarkCorrelator_smul_spin W ρ ψ A F f i v v hvv, neg_one_mul] at hs
  have := congrArg Complex.re hs
  rw [Complex.neg_re, Complex.conj_re] at this
  linarith

/-- The light-cone profile of the quark fields acted on by the same spin endomorphism `S` is
integrable exactly when the profile with the congruent spin insertion `S† A S` is. -/
theorem integrable_quarkGluonQuarkLightConeProfile_endLift_iff (S : Module.End ℂ Dirac) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F f i v u) ↔
      Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint S * (A * S)) F f i v u) := by
  rw [funext (quarkGluonQuarkLightConeProfile_endLift W ρ ψ A F f i v u S)]

/-- **Spin congruence of the correlator.** Acting by the same spin endomorphism `S` on both quark
fields transforms the spin insertion of the correlator by congruence, `A ↦ S† A S`. -/
theorem regularQuarkGluonQuarkCorrelator_endLift (S : Module.End ℂ Dirac)
    (hS : Integrable (quarkGluonQuarkLightConeProfile W ρ
      (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F f i v u)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F f
        i v u hS x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ ψ (chiralAdjoint S * (A * S)) F f i v u
        ((integrable_quarkGluonQuarkLightConeProfile_endLift_iff W ρ ψ A F f i v u S).1 hS)
        x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    funext (quarkGluonQuarkLightConeProfile_endLift W ρ ψ A F f i v u S)]

/-! ### The helicity matrix -/

section Matrix

variable {ι : Type*} (us : ι → MomentumEigenstate T p)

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

/-- Replacing the spin insertion by an equal one, with the integrability hypothesis transported
along the equality, does not change the helicity matrix. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_congr_spin {A' : Module.End ℂ Dirac} (hA : A = A')
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A' F f i us (fun a b => hA ▸ h a b) x₁ x₂ =
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ := by
  subst hA
  rfl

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

/-- The helicity matrix of the zero spin insertion vanishes. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelatorMatrix_zero_spin (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ 0 F f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_zero_spin W ρ ψ F f i (us a) (us b))
        x₁ x₂ = 0 := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_zero_spin W ρ ψ F f i (us a) (us b) x₁ x₂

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

/-- The helicity matrix is linear in a finite combination of spin insertions. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_sum_smul_spin {κ : Type*} (s : Finset κ)
    (z : κ → ℂ) {Γ : κ → Module.End ℂ Dirac}
    (h : ∀ k a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (Γ k) F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (∑ k ∈ s, z k • Γ k) F f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f i
          (us a) (us b) s z fun k _ => h k a b) x₁ x₂ =
      ∑ k ∈ s, z k • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (Γ k) F f i us (h k) x₁ x₂ := by
  ext a b
  simpa [Matrix.sum_apply] using regularQuarkGluonQuarkCorrelator_sum_smul_spin W ρ ψ F f i
    (us a) (us b) s z (fun k => h k a b) x₁ x₂

/-- Rescaling the field-strength insertion rescales the helicity matrix. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelatorMatrix_smul_fieldStrength (z : ℂ)
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A (z • F) f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_smul_fieldStrength W ρ ψ A F f i
          (us a) (us b) (h a b) z) x₁ x₂ =
      z • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_smul_fieldStrength W ρ ψ A F f i (us a) (us b) (h a b) z
    x₁ x₂

/-- The helicity matrix is additive in the field-strength insertion. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_add_fieldStrength
    (F' : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (h' : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F' f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A (F + F') f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_add_fieldStrength W ρ ψ A F f i
          (us a) (us b) (h a b) F' (h' a b)) x₁ x₂ =
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ +
        regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F' f i us h' x₁ x₂ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_add_fieldStrength W ρ ψ A F f i (us a) (us b) (h a b) F'
    (h' a b) x₁ x₂

/-- **Hermiticity of the helicity matrix**: the adjoint spin insertion and the adjoint field
strength, with the two momentum fractions exchanged, give the conjugate transpose. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_swap
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    {F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} (hF : ∀ x y, ⟪F' 0 i x, y⟫_ℂ = ⟪x, F 0 i y⟫_ℂ)
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint A) F' f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_swap W ρ ψ A F f i (us b) (us a)
          (h b a) hF) x₂ x₁ =
      (regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂)ᴴ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_swap W ρ ψ A F f i (us b) (us a) (h b a) hF x₁ x₂

/-- A simultaneous gauge transformation of the links, the quark fields and the field strength
preserves the helicity matrix. -/
@[simp]
theorem regularQuarkGluonQuarkCorrelatorMatrix_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_gaugeLink_smul W ρ ψ A F f i
          (us a) (us b) (h a b) Ω) x₁ x₂ =
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_gaugeLink_smul W ρ ψ A F f i (us a) (us b) (h a b) Ω x₁ x₂

/-- Acting by the same spin endomorphism `S` on both quark fields transforms the spin insertion of
the helicity matrix by congruence, `A ↦ S† A S`. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_endLift (S : Module.End ℂ Dirac)
    (hS : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ
      (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F f i (us a) (us b))) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A F
        f i us hS x₁ x₂ =
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint S * (A * S)) F f i us
        (fun a b => (integrable_quarkGluonQuarkLightConeProfile_endLift_iff W ρ ψ A F f i
          (us a) (us b) S).1 (hS a b)) x₁ x₂ := by
  ext a b
  exact regularQuarkGluonQuarkCorrelator_endLift W ρ ψ A F f i (us a) (us b) S (hS a b) x₁ x₂

end Matrix

/-! ### Chiral-even and chiral-odd correlators -/

/-- **Chirality split of the light-cone profile.** The light-cone profiles of the left-handed and of
the right-handed projections of the quark fields add up to the profile with the chiral-even part
of the spin insertion. -/
theorem quarkGluonQuarkLightConeProfile_leftChiralProjector_add_rightChiralProjector (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u l +
      quarkGluonQuarkLightConeProfile W ρ
          (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
          A F f i v u l =
      quarkGluonQuarkLightConeProfile W ρ ψ (chiralEvenPart A) F f i v u l := by
  rw [quarkGluonQuarkLightConeProfile_endLift, quarkGluonQuarkLightConeProfile_endLift,
    ← quarkGluonQuarkLightConeProfile_add_spin, chiralAdjoint_leftChiralProjector,
    chiralAdjoint_rightChiralProjector, chiralEvenPart_apply, mul_assoc, mul_assoc]

/-- The light-cone profile with the chiral-even part of the spin insertion is integrable when the
profiles of the left-handed and of the right-handed projections of the quark fields are. -/
theorem integrable_quarkGluonQuarkLightConeProfile_chiralEvenPart
    (hL : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u))
    (hR : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (chiralEvenPart A) F f i v u) := by
  have e : chiralEvenPart A =
      chiralAdjoint leftChiralProjector * (A * leftChiralProjector) +
        chiralAdjoint rightChiralProjector * (A * rightChiralProjector) := by
    rw [chiralAdjoint_leftChiralProjector, chiralAdjoint_rightChiralProjector,
      chiralEvenPart_apply, mul_assoc, mul_assoc]
  rw [e]
  exact integrable_quarkGluonQuarkLightConeProfile_add_spin W ρ ψ _ F f i v u
    ((integrable_quarkGluonQuarkLightConeProfile_endLift_iff W ρ ψ A F f i v u _).1 hL) _
    ((integrable_quarkGluonQuarkLightConeProfile_endLift_iff W ρ ψ A F f i v u _).1 hR)

/-- **Chirality split of the correlator.** The correlators of the left-handed and of the
right-handed projections of the quark fields add up to the correlator with the chiral-even part
`P_L A P_L + P_R A P_R` of the spin insertion, when both projected light-cone profiles are
integrable. -/
theorem regularQuarkGluonQuarkCorrelator_leftChiralProjector_add_rightChiralProjector
    (hL : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u))
    (hR : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u hL x₁ x₂ +
      regularQuarkGluonQuarkCorrelator W ρ
          (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
          A F f i v u hR x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ ψ (chiralEvenPart A) F f i v u
        (integrable_quarkGluonQuarkLightConeProfile_chiralEvenPart W ρ ψ A F f i v u hL hR)
        x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_endLift, regularQuarkGluonQuarkCorrelator_endLift,
    ← regularQuarkGluonQuarkCorrelator_add_spin]
  simp only [chiralAdjoint_leftChiralProjector, chiralAdjoint_rightChiralProjector,
    chiralEvenPart_apply, mul_assoc]

/-- The light-cone profile of a spin insertion commuting with `γ⁵` is integrable when the profiles
of the left-handed and of the right-handed projections of the quark fields are. -/
theorem integrable_quarkGluonQuarkLightConeProfile_of_commute_gamma5 (hA : Commute gamma5 A)
    (hL : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u))
    (hR : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u) := by
  simpa only [chiralEvenPart_eq_self_iff.2 hA] using
    integrable_quarkGluonQuarkLightConeProfile_chiralEvenPart W ρ ψ A F f i v u hL hR

/-- **Chiral-even correlators connect equal chiralities.** For a spin insertion commuting with
`γ⁵`, such as the vector and axial insertions `γ⁰ γ⁺` and `γ⁰ γ⁺ γ⁵`, the correlator is the sum of
the correlators of the left-handed and of the right-handed projections of the quark fields, when
both projected light-cone profiles are integrable. -/
theorem regularQuarkGluonQuarkCorrelator_eq_leftChiralProjector_add_rightChiralProjector
    (hA : Commute gamma5 A)
    (hL : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u))
    (hR : Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ A F f i v u
        (integrable_quarkGluonQuarkLightConeProfile_of_commute_gamma5 W ρ ψ A F f i v u hA hL hR)
        x₁ x₂ =
      regularQuarkGluonQuarkCorrelator W ρ
          (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z)) A F f i v u hL
          x₁ x₂ +
        regularQuarkGluonQuarkCorrelator W ρ
          (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z)) A F f i v u hR
          x₁ x₂ := by
  rw [regularQuarkGluonQuarkCorrelator_leftChiralProjector_add_rightChiralProjector]
  simp only [chiralEvenPart_eq_self_iff.2 hA]

/-- **Chiral-odd profiles connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the light-cone profile of the left-handed projections of the quark fields vanishes. -/
theorem quarkGluonQuarkLightConeProfile_leftChiralProjector_eq_zero
    (hA : gamma5 * A = -(A * gamma5)) :
    quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u = 0 := by
  funext l
  rw [quarkGluonQuarkLightConeProfile_endLift, chiralAdjoint_leftChiralProjector,
    leftChiralProjector_mul_mul_leftChiralProjector_eq_zero hA,
    quarkGluonQuarkLightConeProfile_zero_spin, Pi.zero_apply]

/-- **Chiral-odd profiles connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the light-cone profile of the right-handed projections of the quark fields vanishes. -/
theorem quarkGluonQuarkLightConeProfile_rightChiralProjector_eq_zero
    (hA : gamma5 * A = -(A * gamma5)) :
    quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u = 0 := by
  funext l
  rw [quarkGluonQuarkLightConeProfile_endLift, chiralAdjoint_rightChiralProjector,
    rightChiralProjector_mul_mul_rightChiralProjector_eq_zero hA,
    quarkGluonQuarkLightConeProfile_zero_spin, Pi.zero_apply]

/-- For a spin insertion anticommuting with `γ⁵`, the light-cone profile of the left-handed
projections of the quark fields is integrable, being zero. -/
theorem integrable_quarkGluonQuarkLightConeProfile_leftChiralProjector
    (hA : gamma5 * A = -(A * gamma5)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u) := by
  rw [quarkGluonQuarkLightConeProfile_leftChiralProjector_eq_zero W ρ ψ A F f i v u hA]
  exact integrable_zero _ _ _

/-- For a spin insertion anticommuting with `γ⁵`, the light-cone profile of the right-handed
projections of the quark fields is integrable, being zero. -/
theorem integrable_quarkGluonQuarkLightConeProfile_rightChiralProjector
    (hA : gamma5 * A = -(A * gamma5)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u) := by
  rw [quarkGluonQuarkLightConeProfile_rightChiralProjector_eq_zero W ρ ψ A F f i v u hA]
  exact integrable_zero _ _ _

/-- **Chiral-odd correlators connect opposite chiralities.** For a spin insertion anticommuting
with `γ⁵`, such as the scalar and tensor insertions `γ⁰` and `γ⁰ σ^{+i}`, the correlator of the
left-handed projections of the quark fields vanishes. -/
theorem regularQuarkGluonQuarkCorrelator_leftChiralProjector_eq_zero
    (hA : gamma5 * A = -(A * gamma5)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ
        (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z))
        A F f i v u
      (integrable_quarkGluonQuarkLightConeProfile_leftChiralProjector W ρ ψ A F f i v u hA)
      x₁ x₂ = 0 := by
  rw [regularQuarkGluonQuarkCorrelator_endLift]
  simp only [chiralAdjoint_leftChiralProjector,
    leftChiralProjector_mul_mul_leftChiralProjector_eq_zero hA,
    regularQuarkGluonQuarkCorrelator_zero_spin]

/-- **Chiral-odd correlators connect opposite chiralities.** For a spin insertion anticommuting
with `γ⁵`, the correlator of the right-handed projections of the quark fields vanishes. -/
theorem regularQuarkGluonQuarkCorrelator_rightChiralProjector_eq_zero
    (hA : gamma5 * A = -(A * gamma5)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ
        (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A F f i v u
      (integrable_quarkGluonQuarkLightConeProfile_rightChiralProjector W ρ ψ A F f i v u hA)
      x₁ x₂ = 0 := by
  rw [regularQuarkGluonQuarkCorrelator_endLift]
  simp only [chiralAdjoint_rightChiralProjector,
    rightChiralProjector_mul_mul_rightChiralProjector_eq_zero hA,
    regularQuarkGluonQuarkCorrelator_zero_spin]

end EpsilonEridani.Particles.Parton.HigherTwist
