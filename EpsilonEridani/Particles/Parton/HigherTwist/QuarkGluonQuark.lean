/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.Parton.TMD.LinkPath
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront

/-!
# The quark-gluon-quark correlator

The twist-three three-parton correlators are forward matrix elements of the trilocal operator

`ψ‾(a) Γ 𝒲[a, b] g F^{+i}(b) 𝒲[b, c] ψ(c)`

with the three points on the light cone, Fourier transformed in the two independent light-cone
separations to give a function of two momentum fractions. This file defines the trilocal, its
light-cone profile and the correlator `F(x₁, x₂)`, and proves that hermiticity of the operator
relates the correlator to itself with the two fractions exchanged.

The field-theoretic model is the one of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the
quark field maps external states to colour-valued Dirac spinors (`QuarkSpinor`), the spin
endomorphism `A` represents `γ⁰Γ`, and the gauge links are those of an external classical gauge
link `TMD.GaugeLink` acting on the colour space `C` through `ρ`. The field-strength insertion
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

## Main definitions

* `HigherTwist.quarkGluonQuarkTrilocal`: the trilocal `⟨v| ψ‾(a) Γ 𝒲 F^{+i}(b) 𝒲 ψ(c) |u⟩`.
* `HigherTwist.quarkGluonQuarkLightConeProfile`: the trilocal at `(λ₁ n̂, 0, λ₂ n̂)`.
* `HigherTwist.quarkGluonQuarkCorrelator`: the correlator `F(x₁, x₂)`.

## Main results

* `HigherTwist.quarkGluonQuarkTrilocal_swap`: **hermiticity** of the trilocal — for a Hermitian
  field-strength insertion, exchanging the states and the two quark points, reversing the order
  of the links and taking the adjoint spin insertion conjugates the trilocal.
* `HigherTwist.quarkGluonQuarkCorrelator_swap`: hermiticity of the correlator,
  `F_{Γ}(x₁, x₂; v, u)‾ = F_{γ⁰Γ†γ⁰}(x₂, x₁; u, v)`.
* `HigherTwist.quarkGluonQuarkCorrelator_self_im`,
  `HigherTwist.quarkGluonQuarkCorrelator_self_re`: on the diagonal `x₁ = x₂` and for equal states,
  the correlator is real for a self-adjoint insertion and purely imaginary for an
  anti-self-adjoint one.
* `HigherTwist.quarkGluonQuarkTrilocal_gaugeLink_smul`,
  `HigherTwist.quarkGluonQuarkCorrelator_gaugeLink_smul`: gauge invariance, with the field
  strength transforming in the adjoint.
* `HigherTwist.quarkGluonQuarkTrilocal_eq_lightConeProfile`: at light-cone positions every pair
  of link paths, at every cutoff, gives the light-cone profile.
* `HigherTwist.quarkGluonQuarkTrilocal_straight_eq_quarkBilocal`: with the identity in place of
  the field strength and the middle point on the line through the quark points, the straight-link
  trilocal is the straight-link quark bilocal `GPD.quarkBilocal`.

## References

* J.-W. Qiu and G. Sterman, *Power corrections in hadronic scattering. 1. Leading 1/Q²
  corrections*, Nucl. Phys. B **378** (1992) 52.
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
between bra `v` and ket `u`. The link `𝒲₁` runs along the link path `L₁` between `a` and `b`
(`L₁.cutoffPath n Λ a b`) and `𝒲₂` along `L₂` between `b` and `c`, with staple legs along `n` cut
off at light-cone distance `Λ`. The colour operator `F b i` is the field-strength insertion with
transverse index `i`, and the spin endomorphism `A` represents `γ⁰Γ`. -/
def quarkGluonQuarkTrilocal (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2)
    (v u : H) : ℂ :=
  ∑ k, ⟪ψ f a v (chiralBasis.coord k),
    ρ (W.pathLink (L₁.cutoffPath n Λ a b)) (F b i (ρ (W.pathLink (L₂.cutoffPath n Λ b c))
      (QuarkSpinor.endLift A (ψ f c u) (chiralBasis.coord k))))⟫_ℂ

theorem quarkGluonQuarkTrilocal_def (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector)
    (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u =
      ∑ k, ⟪ψ f a v (chiralBasis.coord k),
        ρ (W.pathLink (L₁.cutoffPath n Λ a b)) (F b i (ρ (W.pathLink (L₂.cutoffPath n Λ b c))
          (QuarkSpinor.endLift A (ψ f c u) (chiralBasis.coord k))))⟫_ℂ := (rfl)

/-- The trilocal expanded in chiral spin components: the matrix of `A` contracts the spin indices
of the two quark fields. -/
theorem quarkGluonQuarkTrilocal_eq_sum (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector)
    (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u =
      ∑ k, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A k j *
        ⟪ψ f a v (chiralBasis.coord k), ρ (W.pathLink (L₁.cutoffPath n Λ a b))
          (F b i (ρ (W.pathLink (L₂.cutoffPath n Λ b c)) (ψ f c u (chiralBasis.coord j))))⟫_ℂ := by
  simp [quarkGluonQuarkTrilocal_def, QuarkSpinor.endLift_apply, Module.End.chiralBasis_coord_comp,
    inner_sum, inner_smul_right]

/-- The trilocal is additive in the spin insertion. -/
@[simp]
theorem quarkGluonQuarkTrilocal_add_spin (A' : Module.End ℂ Dirac) (n : Lorentz.Vector) (Λ : ℝ)
    (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ (A + A') F f L₁ L₂ n Λ a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u +
        quarkGluonQuarkTrilocal W ρ ψ A' F f L₁ L₂ n Λ a b c i v u := by
  simp only [quarkGluonQuarkTrilocal_eq_sum, map_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Rescaling the spin insertion rescales the trilocal. -/
@[simp]
theorem quarkGluonQuarkTrilocal_smul_spin (z : ℂ) (n : Lorentz.Vector) (Λ : ℝ)
    (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ (z • A) F f L₁ L₂ n Λ a b c i v u =
      z * quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u := by
  simp only [quarkGluonQuarkTrilocal_eq_sum, map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- **Hermiticity of the trilocal.** For a Hermitian field-strength insertion, complex conjugation
exchanges the states and the two quark points, traverses each link path in the opposite
direction (so `L₂` comes first and `L₁` second) and takes the adjoint of the spin insertion. -/
theorem quarkGluonQuarkTrilocal_swap {b : Lorentz.Vector} {i : Fin 2} (hF : (F b i).IsSymmetric)
    (n : Lorentz.Vector) (Λ : ℝ) (a c : Lorentz.Vector) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ (chiralAdjoint A) F f L₂ L₁ n Λ c b a i u v =
      conj (quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u) := by
  rw [quarkGluonQuarkTrilocal_eq_sum, quarkGluonQuarkTrilocal_eq_sum, Finset.sum_comm]
  simp only [map_sum, map_mul, Module.End.toMatrix_chiralAdjoint, Matrix.conjTranspose_apply,
    Complex.star_def]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_conj_symm, TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv W L₂,
    TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv W L₁, map_inv, map_inv,
    LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.inner_map_eq_flip, hF, LinearIsometryEquiv.inner_map_eq_flip]

/-- **Gauge invariance of the trilocal.** Gauge transforming the quark fields by `Ω`, the gauge
link by `Ω • W` and the field-strength insertion in the adjoint, `F z i ↦ ρ(Ω z) F z i ρ(Ω z)⁻¹`,
preserves the trilocal along every pair of link paths. -/
theorem quarkGluonQuarkTrilocal_gaugeLink_smul (Ω : Lorentz.Vector → G) (n : Lorentz.Vector)
    (Λ : ℝ) (a b c : Lorentz.Vector) (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).symm.toLinearEquiv.toLinearMap) f L₁ L₂ n Λ a b c i v u =
      quarkGluonQuarkTrilocal W ρ ψ A F f L₁ L₂ n Λ a b c i v u := by
  simp only [quarkGluonQuarkTrilocal_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    TMD.LinkPath.pathLink_cutoffPath_smul, map_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, map_inv, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

/-- Along the straight line both links are the straight links `W a b` and `W b c`. -/
@[simp]
theorem quarkGluonQuarkTrilocal_straight (n : Lorentz.Vector) (Λ : ℝ) (a b c : Lorentz.Vector)
    (i : Fin 2) (v u : H) :
    quarkGluonQuarkTrilocal W ρ ψ A F f .straight .straight n Λ a b c i v u =
      ∑ k, ⟪ψ f a v (chiralBasis.coord k), ρ (W a b) (F b i (ρ (W b c)
        (QuarkSpinor.endLift A (ψ f c u) (chiralBasis.coord k))))⟫_ℂ := by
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
  simp [quarkGluonQuarkTrilocal_def, GPD.quarkBilocalOfLink_def, h]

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

/-- Hermiticity of the light-cone profile: for a Hermitian field strength at the origin,
conjugation exchanges the states and the two light-cone positions and takes the adjoint spin
insertion. -/
theorem quarkGluonQuarkLightConeProfile_swap (hF : (F 0 i).IsSymmetric) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W ρ ψ (chiralAdjoint A) F f i u v l.swap =
      conj (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l) := by
  simpa only [quarkGluonQuarkLightConeProfile_def, Prod.fst_swap, Prod.snd_swap] using
    quarkGluonQuarkTrilocal_swap W ρ ψ A F f .straight .straight hF (ofLightFront 0 1 0) 0
      (l.1 • ofLightFront 0 1 0) (l.2 • ofLightFront 0 1 0) v.val u.val

/-- Gauge invariance of the light-cone profile. -/
theorem quarkGluonQuarkLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).symm.toLinearEquiv.toLinearMap) f i v u l =
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := by
  rw [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkLightConeProfile_def,
    quarkGluonQuarkTrilocal_gaugeLink_smul]

/-- The forward quark-gluon-quark correlator `F(x₁, x₂)` of the states `v` and `u` of momentum `p`:
the light-cone profile Fourier transformed with phase `exp(i p⁺ (x₂ λ₂ - x₁ λ₁))` and measure
`dλ₁ dλ₂ / (2π)²`. Here `x₁` is the momentum fraction of the left quark field, `x₂` that of the
right quark field, and the gluon carries `x₁ - x₂`. The integral is the Bochner integral, so the
correlator is the Fourier transform of the profile when the profile is integrable. -/
def quarkGluonQuarkCorrelator (x₁ x₂ : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : ℝ × ℝ,
    Complex.exp (↑(plusComponent p * (x₂ * l.2 - x₁ * l.1)) * Complex.I) *
      quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l

theorem quarkGluonQuarkCorrelator_def (x₁ x₂ : ℝ) :
    quarkGluonQuarkCorrelator W ρ ψ A F f i v u x₁ x₂ =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : ℝ × ℝ,
        Complex.exp (↑(plusComponent p * (x₂ * l.2 - x₁ * l.1)) * Complex.I) *
          quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u l := (rfl)

/-- Rescaling the spin insertion rescales the correlator. -/
@[simp]
theorem quarkGluonQuarkCorrelator_smul_spin (z : ℂ) (x₁ x₂ : ℝ) :
    quarkGluonQuarkCorrelator W ρ ψ (z • A) F f i v u x₁ x₂ =
      z * quarkGluonQuarkCorrelator W ρ ψ A F f i v u x₁ x₂ := by
  simp only [quarkGluonQuarkCorrelator_def, quarkGluonQuarkLightConeProfile_smul_spin,
    mul_left_comm _ z, integral_const_mul]

/-- The correlator is additive in the spin insertion on integrable profiles. -/
theorem quarkGluonQuarkCorrelator_add_spin (A' : Module.End ℂ Dirac)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i v u))
    (h' : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A' F f i v u)) (x₁ x₂ : ℝ) :
    quarkGluonQuarkCorrelator W ρ ψ (A + A') F f i v u x₁ x₂ =
      quarkGluonQuarkCorrelator W ρ ψ A F f i v u x₁ x₂ +
        quarkGluonQuarkCorrelator W ρ ψ A' F f i v u x₁ x₂ := by
  have hb : ∀ᵐ l : ℝ × ℝ ∂volume,
      ‖Complex.exp (↑(plusComponent p * (x₂ * l.2 - x₁ * l.1)) * Complex.I)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun l => by simp [Complex.norm_exp]
  have hm : AEStronglyMeasurable
      (fun l : ℝ × ℝ => Complex.exp (↑(plusComponent p * (x₂ * l.2 - x₁ * l.1)) * Complex.I)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  simp only [quarkGluonQuarkCorrelator_def, quarkGluonQuarkLightConeProfile_add_spin, mul_add,
    integral_add (h.bdd_mul hm hb) (h'.bdd_mul hm hb)]

/-- **Hermiticity of the quark-gluon-quark correlator.** For a Hermitian field strength at the
origin, `F_{Γ}(x₁, x₂; v, u)‾ = F_{γ⁰Γ†γ⁰}(x₂, x₁; u, v)`: conjugation exchanges the two momentum
fractions and the two states and takes the adjoint spin insertion. No integrability is needed. -/
theorem quarkGluonQuarkCorrelator_swap (hF : (F 0 i).IsSymmetric) (x₁ x₂ : ℝ) :
    quarkGluonQuarkCorrelator W ρ ψ (chiralAdjoint A) F f i u v x₂ x₁ =
      conj (quarkGluonQuarkCorrelator W ρ ψ A F f i v u x₁ x₂) := by
  rw [quarkGluonQuarkCorrelator_def, quarkGluonQuarkCorrelator_def, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat, Complex.conj_ofReal]
  · -- the swap `(λ₁, λ₂) ↦ (λ₂, λ₁)` preserves the product measure `volume = volume.prod volume`
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
    simp only [quarkGluonQuarkLightConeProfile_swap W ρ ψ A F f i v u hF, map_mul,
      ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Prod.fst_swap, Prod.snd_swap]
    congr 2
    push_cast
    ring

/-- On the diagonal `x₁ = x₂` and for equal states, the correlator of a self-adjoint spin insertion
with a Hermitian field strength is real. -/
theorem quarkGluonQuarkCorrelator_self_im (hA : chiralAdjoint A = A) (hF : (F 0 i).IsSymmetric)
    (x : ℝ) : (quarkGluonQuarkCorrelator W ρ ψ A F f i v v x x).im = 0 := by
  have h := quarkGluonQuarkCorrelator_swap W ρ ψ A F f i v v hF x x
  rw [hA] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- On the diagonal `x₁ = x₂` and for equal states, the correlator of an anti-self-adjoint spin
insertion with a Hermitian field strength is purely imaginary. -/
theorem quarkGluonQuarkCorrelator_self_re (hA : chiralAdjoint A = -A) (hF : (F 0 i).IsSymmetric)
    (x : ℝ) : (quarkGluonQuarkCorrelator W ρ ψ A F f i v v x x).re = 0 := by
  have h := quarkGluonQuarkCorrelator_swap W ρ ψ A F f i v v hF x x
  rw [hA, ← neg_one_smul ℂ A, quarkGluonQuarkCorrelator_smul_spin] at h
  have := congrArg Complex.re h
  simp only [neg_mul, one_mul, Complex.neg_re, Complex.conj_re] at this
  linarith

/-- Gauge invariance of the correlator. -/
theorem quarkGluonQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x₁ x₂ : ℝ) :
    quarkGluonQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) A
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).symm.toLinearEquiv.toLinearMap) f i v u x₁ x₂ =
      quarkGluonQuarkCorrelator W ρ ψ A F f i v u x₁ x₂ := by
  simp only [quarkGluonQuarkCorrelator_def, quarkGluonQuarkLightConeProfile_gaugeLink_smul]

end EpsilonEridani.Particles.Parton.HigherTwist
