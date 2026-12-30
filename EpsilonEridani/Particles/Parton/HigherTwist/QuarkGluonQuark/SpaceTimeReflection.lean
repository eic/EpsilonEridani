/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.Basic
public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Relativity.Fermions.Dirac.SpaceTimeReflection
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Group.MeasureExtensions

/-!
# Space-time reflection of the quark-gluon-quark correlator

The antiunitary space-time reflection `z ↦ -z` (the product `PT` of parity and time reversal)
fixes four-momenta and maps the light-cone positions `λ₁ n̂`, `0`, `λ₂ n̂` of the trilocal
`ψ‾(λ₁ n̂) Γ 𝒲 g F^{+i}(0) 𝒲 ψ(λ₂ n̂)` to `-λ₁ n̂`, `0`, `-λ₂ n̂`. Since the three points stay on
one light-like line, the straight links stay straight, and the reflection relates the
quark-gluon-quark correlator `F(x₁, x₂)` of
`EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.Basic` to itself, at the same momentum
fractions, rather than to a correlator with a different link path.

The reflection is given by transformation laws, as in
`EpsilonEridani.Particles.Parton.GTMD.Correlator.SpaceTimeReflection`. On the external states it is
an antilinear map `Θ` reversing translations (`MomentumEigenstate.mapAntilinear`); on colour it is
an antiunitary map `κ`; the reflected link along `-a → -b` is the image `θ (W a b)` of the original
link under a group homomorphism `θ` compatible with `κ`; and the chiral components of the
reflected quark field `ψ'` at `-a` on `Θ w` are the `κ`-images of those of `ψ` at `a` on `w`.
The new ingredient is the field strength. A link `P exp(-i g ∫ A)` transforms as stated when the
vector potential transforms as `A^μ(z) ↦ κ A^μ(-z) κ⁻¹`. The field strength
`F^{μν} = ∂^μ A^ν - ∂^ν A^μ - i g [A^μ, A^ν]` then picks up one sign from the reversal of the
derivatives, `F^{μν}(z) ↦ -κ F^{μν}(-z) κ⁻¹`. At the origin, where the field strength of the
trilocal sits, the reflected insertion `F'` therefore satisfies `F' 0 i (κ x) = -κ (F 0 i x)`.

With these laws the light-cone profile in the reflected background between the reflected states
is minus the complex conjugate of the original profile with the chirally conjugated insertion at
the reflected separation (`quarkGluonQuarkLightConeProfile_spaceTimeReflection`), and the
correlator is minus the complex conjugate of the original one at the same momentum fractions
(`regularQuarkGluonQuarkCorrelator_spaceTimeReflection`). With the spin matrix `S = γ⁵ γ²` of the
space-time reflection acting on the reflected quark field and a Dirac structure with
`S Γ* S = c • Γ`, `c` real, the correlator with insertion `γ⁰ Γ` is `-c` times the complex
conjugate of the original one (`regularQuarkGluonQuarkCorrelator_spaceTimeReflection_of_eq_smul`).

In a reflection-invariant theory the reflected background is the original one, and the
correlator between the reflected states is `-c` times the complex conjugate of the correlator
between the original states (`regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_mul_conj`).
Combined with hermiticity (`regularQuarkGluonQuarkCorrelator_swap`), the complex conjugation
disappears and the reflection exchanges the two momentum fractions: for a Hermitian field strength
at the origin and a Dirac structure whose insertion `γ⁰ Γ` is self-adjoint,

`c F(x₂, x₁; u, v) = -F(x₁, x₂; Θ v, Θ u)`

(`mul_regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear`). For a nucleon state `u` of
transverse spin `S_T`, the reflected state `Θ u` has spin `-S_T` up to a phase, so the difference
`F(x₁, x₂; u, u) - F(x₁, x₂; Θ u, Θ u)` is the part of the forward correlator odd in the
transverse spin. It satisfies `D(x₁, x₂) = c D(x₂, x₁)`
(`regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap`). For the vector structure
`Γ = /n`, with `c = 1`, this part is symmetric in the two momentum fractions
(`regularQuarkGluonQuarkCorrelator_vector_sub_mapAntilinear_swap`): for `Γ = γ⁺` it
is the combination parametrised by the Efremov-Teryaev-Qiu-Sterman function `T_F(x₁, x₂)`. For
the axial structure `Γ = /n γ⁵`, with `c = -1`, it is antisymmetric
(`regularQuarkGluonQuarkCorrelator_axial_sub_mapAntilinear_eq_neg_swap`).

## Main results

* `quarkGluonQuarkLightConeProfile_spaceTimeReflection`: the light-cone profile in the
  reflected background between the reflected states is minus the complex conjugate of the
  original profile with insertion `chiralConj A` at the reflected separation.
* `regularQuarkGluonQuarkCorrelator_spaceTimeReflection`: the correlator in the
  reflected background between the reflected states is minus the complex conjugate of the
  original correlator with insertion `chiralConj A`, at the same momentum fractions.
* `regularQuarkGluonQuarkCorrelator_spaceTimeReflection_of_eq_smul`: with the spin
  action `γ⁵ γ²` and `S Γ* S = c • Γ`, `c` real, the correlator with insertion `γ⁰ Γ` is `-c`
  times the complex conjugate of the original one.
* `regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_mul_conj`: in a reflection-invariant theory
  the correlator with insertion `γ⁰ Γ` between the reflected states is `-c` times the complex
  conjugate of the correlator between the original states.
* `mul_regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear`: in a
  reflection-invariant theory, for a Hermitian field strength and a self-adjoint insertion `γ⁰ Γ`,
  `c F(x₂, x₁; u, v) = -F(x₁, x₂; Θ v, Θ u)`.
* `regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap`: the difference
  between the correlators of a state and of its reflection satisfies `D(x₁, x₂) = c D(x₂, x₁)`.
* `regularQuarkGluonQuarkCorrelator_vector_sub_mapAntilinear_swap`,
  `regularQuarkGluonQuarkCorrelator_axial_sub_mapAntilinear_eq_neg_swap`:
  this difference is symmetric for the vector structures `/n` and antisymmetric for the axial
  structures `/n γ⁵`.

## References

* J.-W. Qiu and G. Sterman, *Single transverse spin asymmetries in direct photon production*,
  Nucl. Phys. B **378** (1992) 52: the correlator `T_F(x₁, x₂)` and its symmetry.
* Z.-B. Kang and J.-W. Qiu, *Evolution of twist-3 multi-parton correlation functions relevant to
  single transverse-spin asymmetry*, Phys. Rev. D **79** (2009) 016003, §II: the symmetric
  correlator `T_{q,F}` and the antisymmetric correlator `T_{Δq,F}`.
* Y. Kanazawa, Y. Koike, A. Metz, D. Pitonyak and M. Schlegel, *Operator constraints for twist-3
  functions and Lorentz invariance properties of twist-3 observables*, Phys. Rev. D **93** (2016)
  054024: the symmetry properties of the quark-gluon-quark correlators from hermiticity and time
  reversal.
* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley
  (1995), §3.6: the transformation of the vector potential under parity and time reversal.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace ComplexConjugate

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {W W' : TMD.GaugeLink Lorentz.Vector G} (ρ : G →* C ≃ₗᵢ[ℂ] C)
  {ψ ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  (A : Module.End ℂ Dirac) {F F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} (f : Flavor)
  (i : Fin 2)
  {κ : C → C} (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ)
  {θ : G →* G} (hρ : ∀ g c, ρ (θ g) (κ c) = κ (ρ g c))
  (hW : ∀ a b, W' (-a) (-b) = θ (W a b))
  (hF : ∀ x, F' 0 i (κ x) = -κ (F 0 i x))
  {Θ : H →ₗ⋆[ℂ] H}
  (hψ : ∀ a w k, ψ' f (-a) (Θ w) (chiralBasis.coord k) = κ (ψ f a w (chiralBasis.coord k)))
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  (hΘ : ∀ a w, T (Multiplicative.ofAdd a) (Θ w) = Θ (T (Multiplicative.ofAdd (-a)) w))
  (v u : MomentumEigenstate T p)

/-! ### The reflection law between two backgrounds -/

section TwoBackgrounds

include hκ hρ hW hF hψ

/-- **Space-time reflection of the light-cone profile.** In the reflected background
(`W'`, `ψ'`, `F'`), between the reflected states and at the separation `l`, the light-cone profile
with insertion `A` is minus the complex conjugate of the original profile (in `W`, `ψ`, `F`) with
the chirally conjugated insertion at the reflected separation `-l`. The sign is that of the field
strength under the reflection. -/
theorem quarkGluonQuarkLightConeProfile_spaceTimeReflection (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W' ρ ψ' A F' f i (v.mapAntilinear Θ hΘ)
        (u.mapAntilinear Θ hΘ) l =
      -conj (quarkGluonQuarkLightConeProfile W ρ ψ (chiralConj A) F f i v u (-l)) := by
  set n := ofLightFront 0 1 0
  have hW₁ : W' (l.1 • n) 0 = θ (W ((-l).1 • n) 0) := by simpa using hW ((-l).1 • n) 0
  have hW₂ : W' 0 (l.2 • n) = θ (W 0 ((-l).2 • n)) := by simpa using hW 0 ((-l).2 • n)
  -- The antiunitary law of the trilocal, with the field strength `-F'` absorbing its sign.
  have key := quarkGluonQuarkTrilocal_eq_conj_chiralConj W ρ ψ A F f .straight .straight κ hκ
    (ψ' := ψ') (W' := W') (F' := (-1 : ℂ) • F') (L₁' := .straight) (L₂' := .straight)
    (n := n) (n' := n) (Λ := 0) (Λ' := 0) (a := (-l).1 • n) (b := 0) (c := (-l).2 • n)
    (a' := l.1 • n) (b' := 0) (c' := l.2 • n) (i := i) (i' := i) (v := v.val) (u := u.val)
    (v' := Θ v.val) (u' := Θ u.val)
    (fun x => by
      simp [TMD.GaugeLink.pathLink_cons_cons, TMD.GaugeLink.pathLink_singleton, hW₁, hρ])
    (fun x => by simp [hF])
    (fun x => by
      simp [TMD.GaugeLink.pathLink_cons_cons, TMD.GaugeLink.pathLink_singleton, hW₂, hρ])
    (fun k => by simpa using hψ ((-l).1 • n) v.val k)
    (fun k => by simpa using hψ ((-l).2 • n) u.val k)
  rw [quarkGluonQuarkTrilocal_smul_fieldStrength] at key
  simp only [quarkGluonQuarkLightConeProfile_def, MomentumEigenstate.val_mapAntilinear]
  linear_combination -key

/-- Space-time reflection preserves integrability of the light-cone profile. -/
theorem integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (chiralConj A) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W' ρ ψ' A F' f i (v.mapAntilinear Θ hΘ)
      (u.mapAntilinear Θ hΘ)) :=
  h.neg.of_eq_conj_neg fun l => by
    rw [quarkGluonQuarkLightConeProfile_spaceTimeReflection ρ A f i hκ hρ hW hF hψ hΘ v u,
      Pi.neg_apply, map_neg]

/-- **Space-time reflection of the quark-gluon-quark correlator.** In the reflected background
(`W'`, `ψ'`, `F'`) and between the reflected states, the correlator with insertion `A` is minus the
complex conjugate of the original correlator (in `W`, `ψ`, `F`) with the chirally conjugated
insertion, at the same momentum fractions `x₁` and `x₂`. -/
theorem regularQuarkGluonQuarkCorrelator_spaceTimeReflection
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (chiralConj A) F f i v u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W' ρ ψ' A F' f i (v.mapAntilinear Θ hΘ)
        (u.mapAntilinear Θ hΘ)
        (integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection ρ A f i hκ hρ hW hF hψ hΘ
          v u h) x₁ x₂ =
      -conj (regularQuarkGluonQuarkCorrelator W ρ ψ (chiralConj A) F f i v u h x₁ x₂) := by
  -- The reflected profile is the conjugate of the reflected profile with insertion `-A*`.
  rw [regularQuarkGluonQuarkCorrelator_eq_conj_of_profile_eq_conj_neg W ρ ψ _ F f i v u
      (integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f i v u h (-1)) _
      (fun l => by
        rw [quarkGluonQuarkLightConeProfile_spaceTimeReflection ρ A f i hκ hρ hW hF hψ hΘ v u,
          quarkGluonQuarkLightConeProfile_smul_spin, map_mul, map_neg, map_one, neg_one_mul]),
    regularQuarkGluonQuarkCorrelator_smul_spin, map_mul, map_neg, map_one, neg_one_mul]

end TwoBackgrounds

/-! ### The spin action and a sign -/

section SpinAction

variable {Γ : Module.End ℂ Dirac} {c : ℂ}

/-- If `S Γ* S = c • Γ` for the spin matrix `S = γ⁵ γ²`, the light-cone profile with the reflected
insertion `(S† γ⁰ Γ S)*`, which is `c • γ⁰ Γ`, is integrable when the profile with insertion `γ⁰ Γ`
is. -/
theorem integrable_quarkGluonQuarkLightConeProfile_chiralConj_spaceTimeReflectionSpin_of_eq_smul
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ
      (chiralConj (chiralAdjoint spaceTimeReflectionSpin *
        (gamma (Sum.inl 0) * Γ * spaceTimeReflectionSpin))) F f i v u) := by
  simpa only [chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul, hΓ,
    mul_smul_comm] using integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f i v u h c

include hκ hρ hW hF hψ

/-- **Space-time reflection of the light-cone profile with a sign.** Let the reflected quark field
carry the spin matrix `S = γ⁵ γ²` of the space-time reflection, and let the Dirac structure `Γ` be
carried to a real multiple of itself, `S Γ* S = c • Γ` with `c` real. Then the light-cone profile
with insertion `γ⁰ Γ` in the reflected background between the reflected states is `-c` times the
complex conjugate of the original profile with the same insertion at the reflected separation. -/
theorem quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (hc : conj c = c) (l : ℝ × ℝ) :
    quarkGluonQuarkLightConeProfile W' ρ
        (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
        (gamma (Sum.inl 0) * Γ) F' f i (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ) l =
      -(c * conj (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u
        (-l))) := by
  rw [quarkGluonQuarkLightConeProfile_endLift,
    quarkGluonQuarkLightConeProfile_spaceTimeReflection ρ _ f i hκ hρ hW hF hψ hΘ v u,
    chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul, hΓ, mul_smul_comm,
    quarkGluonQuarkLightConeProfile_smul_spin, map_mul, hc]

/-- Space-time reflection with the spin action `γ⁵ γ²` preserves integrability of the light-cone
profile with insertion `γ⁰ Γ`, when `S Γ* S` is a multiple of `Γ`. -/
theorem integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W' ρ
      (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
      (gamma (Sum.inl 0) * Γ) F' f i (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)) :=
  (integrable_quarkGluonQuarkLightConeProfile_endLift_iff W' ρ ψ' _ F' f i _ _ _).2
    (integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection ρ _ f i hκ hρ hW hF hψ hΘ v u
      (integrable_quarkGluonQuarkLightConeProfile_chiralConj_spaceTimeReflectionSpin_of_eq_smul ρ
        f i v u hΓ h))

/-- **Space-time reflection of the correlator with a sign.** Let the reflected quark field carry
the spin matrix `S = γ⁵ γ²` of the space-time reflection, and let `S Γ* S = c • Γ` with `c` real.
Then the correlator with insertion `γ⁰ Γ` in the reflected background between the reflected states
is `-c` times the complex conjugate of the original correlator with the same insertion, at the same
momentum fractions. -/
theorem regularQuarkGluonQuarkCorrelator_spaceTimeReflection_of_eq_smul
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (hc : conj c = c)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W' ρ
        (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
        (gamma (Sum.inl 0) * Γ) F' f i (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
        (integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hW
          hF hψ hΘ v u hΓ h) x₁ x₂ =
      -(c * conj (regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u h
        x₁ x₂)) := by
  -- The spin action turns the insertion into `S† γ⁰ Γ S`, whose chiral conjugate is `c • γ⁰ Γ`.
  rw [regularQuarkGluonQuarkCorrelator_endLift W' ρ ψ' _ F' f i _ _ spaceTimeReflectionSpin,
    regularQuarkGluonQuarkCorrelator_spaceTimeReflection ρ _ f i hκ hρ hW hF hψ hΘ v u
      (integrable_quarkGluonQuarkLightConeProfile_chiralConj_spaceTimeReflectionSpin_of_eq_smul ρ
        f i v u hΓ h)]
  simp only [chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul, hΓ,
    mul_smul_comm, regularQuarkGluonQuarkCorrelator_smul_spin W ρ ψ _ F f i v u h c, map_mul, hc]

end SpinAction

/-! ### A reflection-invariant theory -/

section Invariant

variable {Γ : Module.End ℂ Dirac} {c : ℂ}
  (hWi : ∀ a b, W (-a) (-b) = θ (W a b)) (hFi : ∀ x, F 0 i (κ x) = -κ (F 0 i x))
  (hψi : ∀ a w k, QuarkSpinor.endLift spaceTimeReflectionSpin (ψ f (-a) (Θ w))
    (chiralBasis.coord k) = κ (ψ f a w (chiralBasis.coord k)))
  (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
  (hc : conj c = c)

include hκ hρ hWi hFi hψi hΓ hc

omit hc in
/-- In a reflection-invariant theory, the light-cone profile with insertion `γ⁰ Γ` between the
reflected states is integrable when the one between the original states is. -/
theorem integrable_quarkGluonQuarkLightConeProfile_mapAntilinear
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
      (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)) := by
  -- The spin action of the involution `S` applied twice gives back the quark field.
  simpa only [QuarkSpinor.endLift_comp_endLift_comp_of_mul_self_eq_one
    spaceTimeReflectionSpin_mul_self] using
    integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hWi
      (F' := F) hFi (ψ' := fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ f z))
      hψi hΘ v u hΓ h

/-- **The correlator in a reflection-invariant theory.** Suppose the reflected background is the
original one: the links satisfy `W (-a) (-b) = θ (W a b)`, the field strength at the origin is odd,
`F 0 i (κ x) = -κ (F 0 i x)`, and the quark field at `-a` on `Θ w`, acted on by the spin matrix
`S = γ⁵ γ²`, has the `κ`-images of the chiral components of the field at `a` on `w`. Then for
`S Γ* S = c • Γ` with `c` real, the correlator with insertion `γ⁰ Γ` between the reflected states is
`-c` times the complex conjugate of the correlator between the original states, at the same
momentum fractions. -/
theorem regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_mul_conj
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i (v.mapAntilinear Θ hΘ)
        (u.mapAntilinear Θ hΘ)
        (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ v u hWi hFi hψi
          hΓ h) x₁ x₂ =
      -(c * conj (regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u h
        x₁ x₂)) := by
  -- The spin action of the involution `S` applied twice gives back the quark field.
  simpa only [QuarkSpinor.endLift_comp_endLift_comp_of_mul_self_eq_one
    spaceTimeReflectionSpin_mul_self] using
    regularQuarkGluonQuarkCorrelator_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hWi
      (F' := F) hFi (ψ' := fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ f z))
      hψi hΘ v u hΓ hc h x₁ x₂

variable (hA : chiralAdjoint (gamma (Sum.inl 0) * Γ) = gamma (Sum.inl 0) * Γ)
  (hFs : (F 0 i).IsSymmetric)

include hA hFs

/-- **Space-time reflection exchanges the momentum fractions.** In a reflection-invariant theory,
for a Hermitian field strength at the origin, a self-adjoint insertion `γ⁰ Γ` and
`S Γ* S = c • Γ` with `c` real, hermiticity removes the complex conjugation from the space-time
reflection law:

`c F(x₂, x₁; u, v) = -F(x₁, x₂; Θ v, Θ u)`. -/
theorem mul_regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u))
    (x₁ x₂ : ℝ) :
    c * regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u v
        (hA ▸ integrable_quarkGluonQuarkLightConeProfile_swap W ρ ψ _ F f i v u h hFs) x₂ x₁ =
      -regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
        (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
        (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ v u hWi hFi hψi
          hΓ h) x₁ x₂ := by
  have hs := regularQuarkGluonQuarkCorrelator_swap W ρ ψ _ F f i v u h (F' := F) hFs x₁ x₂
  simp only [hA] at hs
  rw [regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_mul_conj ρ f i hκ hρ hΘ v u hWi hFi hψi
    hΓ hc h, ← hs, neg_neg]

/-- **The part odd under the reflection of the state.** In a reflection-invariant theory, let `u`
be a state whose double reflection is a phase times itself, `Θ (Θ u) = ζ • u` with `|ζ| = 1`. For
a Hermitian field strength at the origin, a self-adjoint insertion `γ⁰ Γ` and `S Γ* S = c • Γ`
with `c` real, the difference `D(x₁, x₂) = F(x₁, x₂; u, u) - F(x₁, x₂; Θ u, Θ u)` satisfies
`D(x₁, x₂) = c D(x₂, x₁)`. For a nucleon state of transverse spin `S_T`, the reflected state has
spin `-S_T` up to a phase, and `D` is twice the part of the forward correlator odd in `S_T`. -/
theorem regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap {ζ : ℂ}
    (hu : Θ (Θ u.val) = ζ • u.val) (hζ : conj ζ * ζ = 1)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u u h x₁ x₂ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi hΓ h) x₁ x₂ =
      c * (regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u u h x₂ x₁ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi hΓ h) x₂ x₁) := by
  set u' := u.mapAntilinear Θ hΘ
  have h' := integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
    hψi hΓ h
  -- The doubly reflected state is `ζ • u`, so it has the same light-cone profile as `u`.
  have hu' : (u'.mapAntilinear Θ hΘ).val = ζ • u.val := by
    rw [MomentumEigenstate.val_mapAntilinear, MomentumEigenstate.val_mapAntilinear, hu]
  have h₁ := mul_regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear ρ f i hκ hρ hΘ u u hWi
    hFi hψi hΓ hc hA hFs h x₁ x₂
  have h₂ := mul_regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear ρ f i hκ hρ hΘ u' u' hWi
    hFi hψi hΓ hc hA hFs h' x₁ x₂
  rw [regularQuarkGluonQuarkCorrelator_eq_of_profile_eq W ρ ψ _ F f i u u h _
    (quarkGluonQuarkLightConeProfile_eq_of_val_eq_smul W ρ ψ _ F f i u u hu' hu' hζ)] at h₂
  linear_combination h₂ - h₁

end Invariant

/-! ### Vector and axial structures -/

/-- **The part odd under reflection is symmetric for a vector structure.** In a
reflection-invariant theory, for a Hermitian field strength at the origin and the Dirac structure
`Γ = /n` of a real vector `n`, the difference `D(x₁, x₂) = F(x₁, x₂; u, u) - F(x₁, x₂; Θ u, Θ u)`
of `regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap` is symmetric,
`D(x₂, x₁) = D(x₁, x₂)`. For `Γ = γ⁺` and a nucleon of transverse spin, this is the combination
parametrised by the Efremov-Teryaev-Qiu-Sterman function `T_F(x₁, x₂)`, and its symmetry is the
symmetry `T_F(x₁, x₂) = T_F(x₂, x₁)`. -/
theorem regularQuarkGluonQuarkCorrelator_vector_sub_mapAntilinear_swap
    (hWi : ∀ a b, W (-a) (-b) = θ (W a b)) (hFi : ∀ x, F 0 i (κ x) = -κ (F 0 i x))
    (hψi : ∀ a w k, QuarkSpinor.endLift spaceTimeReflectionSpin (ψ f (-a) (Θ w))
      (chiralBasis.coord k) = κ (ψ f a w (chiralBasis.coord k)))
    (hFs : (F 0 i).IsSymmetric) (n : Lorentz.Vector) {ζ : ℂ}
    (hu : Θ (Θ u.val) = ζ • u.val) (hζ : conj ζ * ζ = 1)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f
      i u u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f i u u h x₂ x₁ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi
            ((spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul n).trans (one_smul ℂ _).symm)
            h)
          x₂ x₁ =
      regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f i u u h x₁ x₂ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi
            ((spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul n).trans (one_smul ℂ _).symm)
            h)
          x₁ x₂ := by
  have := regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap ρ f i hκ hρ hΘ u hWi hFi
    hψi ((spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul n).trans (one_smul ℂ _).symm)
    (map_one _)
    (by simpa only [vectorSpinInsertion_apply] using chiralAdjoint_vectorSpinInsertion n) hFs hu
    hζ h x₁ x₂
  rw [one_mul] at this
  exact this.symm

/-- **The part odd under reflection is antisymmetric for an axial structure.** In a
reflection-invariant theory, for a Hermitian field strength at the origin and the Dirac structure
`Γ = /n γ⁵` of a real vector `n`, the difference
`D(x₁, x₂) = F(x₁, x₂; u, u) - F(x₁, x₂; Θ u, Θ u)` of
`regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap` is antisymmetric,
`D(x₂, x₁) = -D(x₁, x₂)`. For `Γ = γ⁺ γ⁵` and a nucleon of transverse spin, this is the
antisymmetry of the correlator `T_{Δq,F}(x₁, x₂)`; in particular `D` vanishes on the diagonal
`x₁ = x₂`. -/
theorem regularQuarkGluonQuarkCorrelator_axial_sub_mapAntilinear_eq_neg_swap
    (hWi : ∀ a b, W (-a) (-b) = θ (W a b)) (hFi : ∀ x, F 0 i (κ x) = -κ (F 0 i x))
    (hψi : ∀ a w k, QuarkSpinor.endLift spaceTimeReflectionSpin (ψ f (-a) (Θ w))
      (chiralBasis.coord k) = κ (ψ f a w (chiralBasis.coord k)))
    (hFs : (F 0 i).IsSymmetric) (n : Lorentz.Vector) {ζ : ℂ}
    (hu : Θ (Θ u.val) = ζ • u.val) (hζ : conj ζ * ζ = 1)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ
      (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f i u u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f i
          u u h x₂ x₁ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi
            ((spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul n).trans
              (neg_one_smul ℂ _).symm)
            h) x₂ x₁ =
      -(regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f
          i u u h x₁ x₂ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi
            ((spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul n).trans
              (neg_one_smul ℂ _).symm)
            h) x₁ x₂) := by
  have := regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap ρ f i hκ hρ hΘ u hWi hFi
    hψi ((spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul n).trans
      (neg_one_smul ℂ _).symm) (by simp)
    (by simpa only [vectorSpinInsertion_apply, mul_assoc] using
      chiralAdjoint_vectorSpinInsertion_mul_gamma5 n) hFs hu hζ h x₁ x₂
  linear_combination this

end EpsilonEridani.Particles.Parton.HigherTwist
