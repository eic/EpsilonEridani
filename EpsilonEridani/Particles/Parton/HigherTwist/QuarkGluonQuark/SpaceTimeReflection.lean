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
between the original states (`regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_conj`).
Combined with hermiticity (`regularQuarkGluonQuarkCorrelator_swap`), the complex conjugation
disappears and the reflection exchanges the two momentum fractions: for a Hermitian field strength
at the origin and a Dirac structure whose insertion `γ⁰ Γ` is self-adjoint,

`c F(x₂, x₁; u, v) = -F(x₁, x₂; Θ v, Θ u)`

(`regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear`). For a nucleon state `u` of
transverse spin `S_T`, the reflected state `Θ u` has spin `-S_T` up to a phase, so the difference
`F(x₁, x₂; u, u) - F(x₁, x₂; Θ u, Θ u)` is the part of the forward correlator odd in the
transverse spin. It satisfies `D(x₁, x₂) = c D(x₂, x₁)`
(`regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap`). For the vector structure
`Γ = /n`, with `c = 1`, this part is symmetric in the two momentum fractions
(`regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_symm_of_gammaMatrix`): for `Γ = γ⁺` it
is the combination parametrised by the Efremov-Teryaev-Qiu-Sterman function `T_F(x₁, x₂)`. For
the axial structure `Γ = /n γ⁵`, with `c = -1`, it is antisymmetric
(`regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_antisymm_of_gammaMatrix_mul_gamma5`).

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
* `regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_conj`: in a reflection-invariant theory
  the correlator with insertion `γ⁰ Γ` between the reflected states is `-c` times the complex
  conjugate of the correlator between the original states.
* `regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear`: in a
  reflection-invariant theory, for a Hermitian field strength and a self-adjoint insertion `γ⁰ Γ`,
  `c F(x₂, x₁; u, v) = -F(x₁, x₂; Θ v, Θ u)`.
* `regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap`: the difference
  between the correlators of a state and of its reflection satisfies `D(x₁, x₂) = c D(x₂, x₁)`.
* `regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_symm_of_gammaMatrix`,
  `regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_antisymm_of_gammaMatrix_mul_gamma5`:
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
  have hW₁ : W' (l.1 • ofLightFront 0 1 0) 0 = θ (W ((-l).1 • ofLightFront 0 1 0) 0) := by
    simpa using hW ((-l).1 • ofLightFront 0 1 0) 0
  have hW₂ : W' 0 (l.2 • ofLightFront 0 1 0) = θ (W 0 ((-l).2 • ofLightFront 0 1 0)) := by
    simpa using hW 0 ((-l).2 • ofLightFront 0 1 0)
  have hv : ∀ k, ψ' f (l.1 • ofLightFront 0 1 0) (Θ v.val) (chiralBasis.coord k) =
      κ (ψ f ((-l).1 • ofLightFront 0 1 0) v.val (chiralBasis.coord k)) := fun k => by
    simpa using hψ ((-l).1 • ofLightFront 0 1 0) v.val k
  have hu : ∀ k, ψ' f (l.2 • ofLightFront 0 1 0) (Θ u.val) (chiralBasis.coord k) =
      κ (ψ f ((-l).2 • ofLightFront 0 1 0) u.val (chiralBasis.coord k)) := fun k => by
    simpa using hψ ((-l).2 • ofLightFront 0 1 0) u.val k
  have key := GPD.quarkBilocalOfOperator_eq_conj_chiralConj ψ A f κ hκ
    (M := (ρ (W ((-l).1 • ofLightFront 0 1 0) 0)).toLinearEquiv.toLinearMap ∘ₗ F 0 i ∘ₗ
      (ρ (W 0 ((-l).2 • ofLightFront 0 1 0))).toLinearEquiv.toLinearMap)
    (M' := (-1 : ℂ) • ((ρ (W' (l.1 • ofLightFront 0 1 0) 0)).toLinearEquiv.toLinearMap ∘ₗ
      F' 0 i ∘ₗ (ρ (W' 0 (l.2 • ofLightFront 0 1 0))).toLinearEquiv.toLinearMap))
    (fun x => by simp [hW₁, hW₂, hρ, hF]) hv hu
  rw [GPD.quarkBilocalOfOperator_smul_operator] at key
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_straight,
    MomentumEigenstate.val_mapAntilinear]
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
  have hP : ∀ l, quarkGluonQuarkLightConeProfile W' ρ ψ' A F' f i (v.mapAntilinear Θ hΘ)
      (u.mapAntilinear Θ hΘ) l =
      conj ((-1 : ℂ) * quarkGluonQuarkLightConeProfile W ρ ψ (chiralConj A) F f i v u (-l)) :=
    fun l => by
      rw [quarkGluonQuarkLightConeProfile_spaceTimeReflection ρ A f i hκ hρ hW hF hψ hΘ v u]
      simp
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    lightConeFourier_eq_conj_of_eq_conj_neg (φ := fun l => (-1 : ℂ) *
      quarkGluonQuarkLightConeProfile W ρ ψ (chiralConj A) F f i v u l) hP,
    lightConeFourier_const_mul]
  simp [map_ofNat, Complex.conj_ofReal]

end TwoBackgrounds

/-! ### The spin action and a sign -/

section SpinAction

variable {Γ : Module.End ℂ Dirac} {c : ℂ}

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
profile with insertion `γ⁰ Γ`, when `S Γ* S` is a real multiple of `Γ`. -/
theorem integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul
    (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
    (hc : conj c = c)
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W' ρ
      (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
      (gamma (Sum.inl 0) * Γ) F' f i (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)) :=
  (h.const_mul (-c)).of_eq_conj_neg fun l => by
    rw [quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hW hF hψ hΘ v u
      hΓ hc, map_mul, map_neg, hc, neg_mul]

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
          hF hψ hΘ v u hΓ hc h) x₁ x₂ =
      -(c * conj (regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u h
        x₁ x₂)) := by
  have hP : ∀ l, quarkGluonQuarkLightConeProfile W' ρ
      (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ' f z))
      (gamma (Sum.inl 0) * Γ) F' f i (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ) l =
      conj (-c * quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u (-l)) :=
    fun l => by
      rw [quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hW hF hψ hΘ
        v u hΓ hc, map_mul, map_neg, hc, neg_mul]
  rw [regularQuarkGluonQuarkCorrelator_def, regularQuarkGluonQuarkCorrelator_def,
    lightConeFourier_eq_conj_of_eq_conj_neg (φ := fun l => -c *
      quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u l) hP,
    lightConeFourier_const_mul]
  simp [hc, map_ofNat, Complex.conj_ofReal]
  ring

end SpinAction

/-! ### A reflection-invariant theory -/

section Invariant

/-- The spin matrix `γ⁵ γ²` of the space-time reflection is an involution, so acting with it twice
on a quark field gives back the field. -/
private theorem endLift_spaceTimeReflectionSpin_comp_endLift_comp
    (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) :
    (fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp
      ((QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ f z))) = ψ := by
  funext f z
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, QuarkSpinor.endLift_endLift,
    spaceTimeReflectionSpin_mul_self, map_one, one_apply_eq_self]

variable {Γ : Module.End ℂ Dirac} {c : ℂ}
  (hWi : ∀ a b, W (-a) (-b) = θ (W a b)) (hFi : ∀ x, F 0 i (κ x) = -κ (F 0 i x))
  (hψi : ∀ a w k, QuarkSpinor.endLift spaceTimeReflectionSpin (ψ f (-a) (Θ w))
    (chiralBasis.coord k) = κ (ψ f a w (chiralBasis.coord k)))
  (hΓ : spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin = c • Γ)
  (hc : conj c = c)

include hκ hρ hWi hFi hψi hΓ hc

/-- In a reflection-invariant theory, the light-cone profile with insertion `γ⁰ Γ` between the
reflected states is integrable when the one between the original states is. -/
theorem integrable_quarkGluonQuarkLightConeProfile_mapAntilinear
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u)) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
      (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)) := by
  simpa only [endLift_spaceTimeReflectionSpin_comp_endLift_comp] using
    integrable_quarkGluonQuarkLightConeProfile_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hWi
      (F' := F) hFi (ψ' := fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ f z))
      hψi hΘ v u hΓ hc h

/-- **The correlator in a reflection-invariant theory.** Suppose the reflected background is the
original one: the links satisfy `W (-a) (-b) = θ (W a b)`, the field strength at the origin is odd,
`F 0 i (κ x) = -κ (F 0 i x)`, and the quark field at `-a` on `Θ w`, acted on by the spin matrix
`S = γ⁵ γ²`, has the `κ`-images of the chiral components of the field at `a` on `w`. Then for
`S Γ* S = c • Γ` with `c` real, the correlator with insertion `γ⁰ Γ` between the reflected states is
`-c` times the complex conjugate of the correlator between the original states, at the same
momentum fractions. -/
theorem regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_conj
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u))
    (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i (v.mapAntilinear Θ hΘ)
        (u.mapAntilinear Θ hΘ)
        (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ v u hWi hFi hψi
          hΓ hc h) x₁ x₂ =
      -(c * conj (regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u h
        x₁ x₂)) := by
  have h' := regularQuarkGluonQuarkCorrelator_spaceTimeReflection_of_eq_smul ρ f i hκ hρ hWi
    (F' := F) hFi (ψ' := fun f z => (QuarkSpinor.endLift spaceTimeReflectionSpin).comp (ψ f z))
    hψi hΘ v u hΓ hc h x₁ x₂
  simpa only [endLift_spaceTimeReflectionSpin_comp_endLift_comp] using h'

variable (hA : chiralAdjoint (gamma (Sum.inl 0) * Γ) = gamma (Sum.inl 0) * Γ)
  (hFs : (F 0 i).IsSymmetric)

include hA hFs

/-- **Space-time reflection exchanges the momentum fractions.** In a reflection-invariant theory,
for a Hermitian field strength at the origin, a self-adjoint insertion `γ⁰ Γ` and
`S Γ* S = c • Γ` with `c` real, hermiticity removes the complex conjugation from the space-time
reflection law:

`c F(x₂, x₁; u, v) = -F(x₁, x₂; Θ v, Θ u)`. -/
theorem regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear
    (h : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i v u))
    (x₁ x₂ : ℝ) :
    c * regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u v
        (hA ▸ integrable_quarkGluonQuarkLightConeProfile_swap W ρ ψ _ F f i v u h hFs) x₂ x₁ =
      -regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
        (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
        (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ v u hWi hFi hψi
          hΓ hc h) x₁ x₂ := by
  have hs := regularQuarkGluonQuarkCorrelator_swap W ρ ψ _ F f i v u h (F' := F) hFs x₁ x₂
  simp only [hA] at hs
  rw [regularQuarkGluonQuarkCorrelator_mapAntilinear_eq_neg_conj ρ f i hκ hρ hΘ v u hWi hFi hψi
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
            hψi hΓ hc h) x₁ x₂ =
      c * (regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u u h x₂ x₁ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi hΓ hc h) x₂ x₁) := by
  set u' := u.mapAntilinear Θ hΘ
  have h' := integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
    hψi hΓ hc h
  -- The doubly reflected state has the same light-cone profile as `u`.
  have hP : quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i
      (u'.mapAntilinear Θ hΘ) (u'.mapAntilinear Θ hΘ) =
      quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) * Γ) F f i u u := by
    funext l
    simp only [u', quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_def,
      MomentumEigenstate.val_mapAntilinear, hu, GPD.quarkBilocalOfOperator_smul_bra,
      GPD.quarkBilocalOfOperator_smul_ket, ← mul_assoc]
    rw [mul_comm ζ, hζ, one_mul]
  have h₁ := regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear ρ f i hκ hρ hΘ u u hWi
    hFi hψi hΓ hc hA hFs h x₁ x₂
  have h₂ := regularQuarkGluonQuarkCorrelator_swap_eq_neg_mapAntilinear ρ f i hκ hρ hΘ u' u' hWi
    hFi hψi hΓ hc hA hFs h' x₁ x₂
  simp only [regularQuarkGluonQuarkCorrelator_def] at h₁ h₂ ⊢
  rw [hP] at h₂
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
theorem regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_symm_of_gammaMatrix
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
            hψi (c := 1) (by rw [one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul])
            (map_one _) h) x₂ x₁ =
      regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f i u u h x₁ x₂ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * gammaMatrix n) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi (c := 1) (by rw [one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul])
            (map_one _) h) x₁ x₂ := by
  have := regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap ρ f i hκ hρ hΘ u hWi hFi
    hψi (c := 1) (by rw [one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul])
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
theorem regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_antisymm_of_gammaMatrix_mul_gamma5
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
            hψi (c := -1)
            (by
              rw [neg_one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul])
            (by simp) h) x₂ x₁ =
      -(regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f
          i u u h x₁ x₂ -
        regularQuarkGluonQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) F f i
          (u.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
          (integrable_quarkGluonQuarkLightConeProfile_mapAntilinear ρ f i hκ hρ hΘ u u hWi hFi
            hψi (c := -1)
            (by
              rw [neg_one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul])
            (by simp) h) x₁ x₂) := by
  -- `γ⁰ /n γ⁵` is self-adjoint: `(γ⁰ /n γ⁵)† = γ⁵ γ⁰ /n`, and `γ⁵` anticommutes with `γ⁰` and `/n`.
  have hA : chiralAdjoint (gamma (Sum.inl 0) * (gammaMatrix n * gamma5)) =
      gamma (Sum.inl 0) * (gammaMatrix n * gamma5) := by
    rw [← mul_assoc, Module.End.chiralAdjoint_mul, chiralAdjoint_gamma5, ←
      vectorSpinInsertion_apply, chiralAdjoint_vectorSpinInsertion, vectorSpinInsertion_apply,
      ← mul_assoc, gamma5_mul_gamma, neg_mul, mul_assoc, gamma5_mul_gammaMatrix, mul_neg, neg_neg,
      mul_assoc]
  have := regularQuarkGluonQuarkCorrelator_sub_mapAntilinear_eq_mul_swap ρ f i hκ hρ hΘ u hWi hFi
    hψi (c := -1)
    (by rw [neg_one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul])
    (by simp) hA hFs hu hζ h x₁ x₂
  linear_combination this

end EpsilonEridani.Particles.Parton.HigherTwist
