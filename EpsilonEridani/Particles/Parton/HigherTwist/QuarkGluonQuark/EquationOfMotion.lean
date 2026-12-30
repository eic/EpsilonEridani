/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Normed.Operator.LinearIsometryExtensions
public import EpsilonEridani.Mathematics.Topology.Algebra.Module.Equiv.AutomorphismGroup
public import EpsilonEridani.Particles.Parton.GPD.LocalOperator
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkConstraint
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.Basic
public import EpsilonEridani.Particles.Parton.MomentumFractionFourier
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.FieldStrength
import EpsilonEridani.Particles.Parton.HigherTwist.EquationOfMotion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The equation-of-motion relation for the scalar quark correlator

The forward correlator with scalar Dirac structure `Γ = 1` defines the chiral-odd twist-three
distribution `e(x)`, and the vector structure `Γ = γ·n̂` the unpolarized distribution `f₁(x)`. The
Dirac equation relates them through a quark-gluon-quark matrix element:

`x M e(x) = m f₁(x) - ½ · (three-parton term)`,

where `m` is the quark mass and `M` the hadron mass. There is no other two-parton term.

The relation is proved from its form in position space. For the bilocal
`S(s) = ⟨v| ψ‾(0) 𝒲 ψ(s n) |u⟩` between states of equal momentum,

`S'(s) = -i m ⟨v| ψ‾(0) /n 𝒲 ψ(s n) |u⟩ + (i/2) G(s)`,

`G(s) = ∑ i, ∫₀ˢ dt ⟨v| ψ‾(-t n) /n /e_i 𝒲 g F^{+i}(0) 𝒲 ψ((s - t) n) |u⟩`,

with `n = L.nMinus` for a light-cone basis `L`, `/n = γ⁺`, and `e_i` an orthonormal frame of the
transverse plane. The proof splits `1 = P₋ + P₊` into the light-cone projectors. The equation of
motion on the light cone, `HigherTwist.hasDerivAt_quarkBilocal_mul_badProjector`, gives the
derivative of the first term from the Dirac equation on `ψ`, and that of the second from the Dirac
equation on `ψ‾`. The transverse covariant derivatives they produce add up to a total transverse
derivative, which vanishes for states of equal momentum, and the variation of the straight link,
which inserts the field strength at every point of the link
(`TMD.GaugeLink.hasDerivAt_parallelogramLink`).

In momentum fraction the derivative becomes multiplication by `-i x`. The relation is stated for the
correlators as tempered distributions, so no integrability of the profiles is needed beyond
integrability against Schwartz functions, and it holds at `x = 0` without dividing by `x`. This step
is `HigherTwist.smulLeftCLM_quarkCorrelator_gamma_inl_zero_of_derivCLM_eq`. It uses only the
distributional derivative of the scalar profile, so it also applies to a profile that satisfies the
position-space equation weakly.

`EpsilonEridani.Particles.Parton.HigherTwist.EquationOfMotion` has the relations for `e`, `g_T` and
`h_L` in which the transverse covariant derivative of the quark field is kept as a correlator of its
own. Here, for `e`, that term is replaced by the field-strength insertion.

## Conventions and hypotheses

The fields, links and states are those of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the
fields are operator-valued only through their action on external states, and the link is an external
classical link with `W = P exp(-i g ∫ A)`. The Dirac equation is `SatisfiesDiracEquationAt`. The
field strength is tied to the link by `TMD.GaugeLink.HasFieldStrengthAt`, for which
`g F^{+i} = -g F(n, e_i)`, because lowering the transverse index costs a sign in the metric
`(+, -, -, -)`.

Fields and links are covariant, up to a unitary colour rotation `τ c`, under the translations `c` in
the span of `n` and `e_i`, for each of the two transverse frame vectors `e_i`: on the two external
states the field satisfies `ψ(z + c) T(c) = τ(c) ψ(z)`, and the link satisfies
`𝒲[a + c, b + c] τ(c) = τ(c) 𝒲[a, b]`. With `τ = 1` this is strict translation covariance.
Together these translations generate all `c` with `n · c = 0`. This restricts the external link to
backgrounds that are homogeneous on the planes of constant `n · z`, since `τ c` does not depend on
position; the dependence on `n · z` is free. When the
represented links and rotations commute with each other, as for `U(1)`, the link around every
parallelogram in such a plane is then trivial and the three-parton term vanishes, so a nonzero term
needs a non-commuting background, such as a constant non-abelian potential.

## Main definitions

* `HigherTwist.quarkGluonQuarkLinkIntegral`: the three-parton term for arbitrary spin insertions
  `X i`, which represent `γ⁰Γ_i`. The term `G(s)` above has `Γ_i = /n /e_i`, so `X i = γ⁰ /n /e_i`.

## Main results

* `HigherTwist.mul_quarkGluonQuarkLinkIntegral_smul_ofLightFront_eq_sum_integral_lightConeProfile`:
  the three-parton term in terms of the light-cone profile that defines `F(x₁, x₂)`.
* `HigherTwist.intervalIntegrable_quarkGluonQuarkTrilocal_of_hasFieldStrengthAt`: the integrand of
  the three-parton term is integrable along the link, for any spin insertion.
* `HigherTwist.hasDerivAt_quarkBilocal_gamma_inl_zero`: the relation in position space, and
  `HigherTwist.hasDerivAt_quarkLightConeProfile_gamma_inl_zero` for the light-cone profiles.
* `HigherTwist.quarkBilocalCovariantDeriv_add_conj_eq_I_mul_integral`: for any spin insertion, the
  covariant derivatives of the two fields along a direction `e` add up to the field-strength
  insertion integrated along the link, when the fields and the link are covariant, up to `τ`, under
  the translations in the span of `n` and `e`.
* `HigherTwist.smulLeftCLM_quarkCorrelator_gamma_inl_zero_of_derivCLM_eq`: the relation in momentum
  fraction for any scalar profile that satisfies the position-space equation as a distribution.
* `HigherTwist.smulLeftCLM_quarkCorrelator_gamma_inl_zero`: **the equation-of-motion relation** for
  the scalar correlator, as an equality of tempered distributions. Its form tested against a
  Schwartz function is `HigherTwist.smulLeftCLM_quarkCorrelator_gamma_inl_zero_apply`.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell-Yan processes*, Nucl. Phys.
  B **375** (1992) 527: the distribution `e(x)` and its decomposition by the equations of motion.
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for polarized
  deep-inelastic leptoproduction*, Nucl. Phys. B **461** (1996) 197: the relation
  `x e = x e_int + (m/M) f₁`, with `e_int` the interaction-dependent part of `e`.
* K. Kanazawa, Y. Koike, A. Metz, D. Pitonyak and M. Schlegel, *Operator constraints for twist-3
  functions and Lorentz invariance properties of twist-3 observables*, Phys. Rev. D **93** (2016)
  054024: the equation-of-motion relations with three-parton correlators.
* I. I. Balitsky and V. M. Braun, *Evolution equations for QCD string operators*, Nucl. Phys. B
  **311** (1989) 541: derivatives of light-ray operators.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory
open Fermion Fermion.Dirac
open LinearMap.BilinForm (LightConeBasis)
open Lorentz.Vector (minkowskiProduct basis)
open LightFront (ofLightFront)
open TemperedDistribution (IsRepresentedBy)
open scoped Lorentz.Vector InnerProductSpace ComplexConjugate SchwartzMap

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]

variable (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor)

/-- The quark bilocal as a function of the values `χ`, `φ` of the two fields: the bilocal of the
identity field, whose states are the spinors themselves. -/
private def pairing (X : Module.End ℂ Dirac) (M : Module.End ℂ C) (χ φ : QuarkSpinor C) : ℂ :=
  GPD.quarkBilocalOfOperator (Flavor := Unit) (H := QuarkSpinor C) (fun _ _ => LinearMap.id) X () M
    0 0 χ φ

private theorem pairing_eq_sum (X : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (χ φ : QuarkSpinor C) :
    pairing X M χ φ = ∑ k, ⟪χ (chiralBasis.coord k), M (φ (chiralBasis.coord k ∘ₗ X))⟫_ℂ := by
  simp [pairing, GPD.quarkBilocalOfOperator_def]

private theorem quarkBilocal_eq_pairing (X : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    GPD.quarkBilocal W ρ ψ X f a b v u =
      pairing X (ρ (W a b)).toLinearEquiv.toLinearMap (ψ f a v) (ψ f b u) := by
  simp [pairing_eq_sum, GPD.quarkBilocal_def, GPD.quarkBilocalOfLink_def,
    GPD.quarkBilocalOfOperator_def]

private theorem conj_pairing (X : Module.End ℂ Dirac) (g : G) (χ φ : QuarkSpinor C) :
    conj (pairing X (ρ g).toLinearEquiv.toLinearMap χ φ) =
      pairing (chiralAdjoint X) (ρ g⁻¹).toLinearEquiv.toLinearMap φ χ := by
  have h := GPD.quarkBilocalOfLink_swap (Flavor := Unit) (H := QuarkSpinor C) ρ
    (fun _ _ => LinearMap.id) X () g 0 0 χ φ
  simpa only [pairing, GPD.quarkBilocalOfLink_def] using h.symm

/-- If displacing both fields and the link between them along `e` leaves the pairing unchanged, the
covariant derivatives of the two fields along `e` add up to minus the variation `R` of the link. -/
private theorem pairing_add_pairing_eq_neg {a w e : Lorentz.Vector}
    {χ φ : Lorentz.Vector → QuarkSpinor C} {Dχ Dφ : QuarkSpinor C} {R : C →L[ℂ] C}
    (hχ : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W a (a + r • e)) (χ (a + r • e) ℓ)) (Dχ ℓ) 0)
    (hφ : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W (a + w) (a + w + r • e)) (φ (a + w + r • e) ℓ))
      (Dφ ℓ) 0)
    (hR : HasDerivAt (fun r : ℝ => ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
      (W.parallelogramLink a w (r • e))) R 0) (X : Module.End ℂ Dirac)
    (hc : ∀ r : ℝ, pairing X (ρ (W (a + r • e) (a + w + r • e))).toLinearEquiv.toLinearMap
      (χ (a + r • e)) (φ (a + w + r • e)) =
        pairing X (ρ (W a (a + w))).toLinearEquiv.toLinearMap (χ a) (φ (a + w))) :
    pairing X (ρ (W a (a + w))).toLinearEquiv.toLinearMap (χ a) Dφ +
      pairing X (ρ (W a (a + w))).toLinearEquiv.toLinearMap Dχ (φ (a + w)) =
      -pairing X (R.toLinearMap ∘ₗ (ρ (W a (a + w))).toLinearEquiv.toLinearMap) (χ a)
        (φ (a + w)) := by
  have hd : HasDerivAt (fun r : ℝ => pairing X
      (ρ (W (a + r • e) (a + w + r • e))).toLinearEquiv.toLinearMap
      (χ (a + r • e)) (φ (a + w + r • e)))
      (∑ k, (⟪χ a (chiralBasis.coord k), (R (ρ (W a (a + w)) (φ (a + w) (chiralBasis.coord k ∘ₗ X)))
          + ρ (W a (a + w)) (Dφ (chiralBasis.coord k ∘ₗ X)))⟫_ℂ +
        ⟪Dχ (chiralBasis.coord k), ρ (W a (a + w)) (φ (a + w) (chiralBasis.coord k ∘ₗ X))⟫_ℂ))
      0 := by
    simp only [pairing_eq_sum]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h₁ := ((continuousLinearMapOfClassMonoidHom (R := ℂ)
      (ρ (W a (a + w)))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hφ (chiralBasis.coord k ∘ₗ X))
    have hR' := (ContinuousLinearMap.restrictScalarsL ℂ C C ℝ ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hR
    have h₂ := (hχ (chiralBasis.coord k)).inner ℂ (hR'.clm_apply h₁)
    convert h₂ using 1
    · funext r
      simp only [W.apply_add_add_eq_inv_mul_parallelogramLink_mul a w, map_mul, map_inv]
      simp [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.inner_map_eq_flip]
    · simp
  have h0 := hd.unique (by simpa only [hc] using hasDerivAt_const (0 : ℝ) _)
  simp only [pairing_eq_sum, inner_add_right, Finset.sum_add_distrib] at h0 ⊢
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe]
  linear_combination h0

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

/-- The three-parton term of an equation of motion, for a spin insertion `X i` accompanying each
component `i` of the field strength:
`∑ i, ∫₀ˢ dt ⟨v| ψ‾(-t n) Γ_i 𝒲 F_i(0) 𝒲 ψ((s - t) n) |u⟩`, where `X i` represents `γ⁰Γ_i`. The
field strength is inserted at every point of the link of length `s` along `n`, and each term is
translated so that the field strength sits at the origin. The scalar bilocal has `Γ_i = /n /e_i`,
that is `X i = γ⁰ /n /e_i`, for a transverse frame `e`. -/
def quarkGluonQuarkLinkIntegral (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) : ℂ :=
  ∑ i, ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ (X i) F f .straight .straight n 0
    (-t • n) 0 ((s - t) • n) i v u

theorem quarkGluonQuarkLinkIntegral_def (F : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (n : Lorentz.Vector) (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s =
      ∑ i, ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ (X i) F f .straight .straight n 0
        (-t • n) 0 ((s - t) • n) i v u := (rfl)

/-- The three-parton term vanishes for a link of length zero. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_zero (F : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (n : Lorentz.Vector) (X : Fin 2 → Module.End ℂ Dirac) (v u : H) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u 0 = 0 := by
  simp [quarkGluonQuarkLinkIntegral_def]

/-- The three-parton term vanishes for the zero spin insertion. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_zero_spin (F : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (n : Lorentz.Vector) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n 0 v u s = 0 := by
  simp [quarkGluonQuarkLinkIntegral_def]

/-- Rescaling the spin insertions rescales the three-parton term. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_smul_spin (z : ℂ)
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n (z • X) v u s =
      z * quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, Pi.smul_apply, quarkGluonQuarkTrilocal_smul_spin,
    intervalIntegral.integral_const_mul, Finset.mul_sum]

/-- The three-parton term is additive in the spin insertions when both integrands are integrable
along the link. -/
theorem quarkGluonQuarkLinkIntegral_add_spin
    {F : Lorentz.Vector → Fin 2 → Module.End ℂ C} {n : Lorentz.Vector}
    {X X' : Fin 2 → Module.End ℂ Dirac} {v u : H} {s : ℝ}
    (hX : ∀ i, IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ (X i) F f
      .straight .straight n 0 (-t • n) 0 ((s - t) • n) i v u) volume 0 s)
    (hX' : ∀ i, IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ (X' i) F f
      .straight .straight n 0 (-t • n) 0 ((s - t) • n) i v u) volume 0 s) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n (X + X') v u s =
      quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s +
        quarkGluonQuarkLinkIntegral W ρ ψ f F n X' v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, Pi.add_apply, quarkGluonQuarkTrilocal_add_spin,
    intervalIntegral.integral_add (hX _) (hX' _), Finset.sum_add_distrib]

/-- Rescaling the field strength rescales the three-parton term. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_smul_fieldStrength (z : ℂ)
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f (z • F) n X v u s =
      z * quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, quarkGluonQuarkTrilocal_smul_fieldStrength,
    intervalIntegral.integral_const_mul, Finset.mul_sum]

/-- The three-parton term vanishes for zero field strength. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_zero_fieldStrength (n : Lorentz.Vector)
    (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f 0 n X v u s = 0 := by
  simpa using quarkGluonQuarkLinkIntegral_smul_fieldStrength W ρ ψ f 0 0 n X v u s

/-- The three-parton term is additive in the field strength when both integrands are integrable
along the link. -/
theorem quarkGluonQuarkLinkIntegral_add_fieldStrength
    {F F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} {n : Lorentz.Vector}
    {X : Fin 2 → Module.End ℂ Dirac} {v u : H} {s : ℝ}
    (hF : ∀ i, IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ (X i) F f
      .straight .straight n 0 (-t • n) 0 ((s - t) • n) i v u) volume 0 s)
    (hF' : ∀ i, IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ (X i) F' f
      .straight .straight n 0 (-t • n) 0 ((s - t) • n) i v u) volume 0 s) :
    quarkGluonQuarkLinkIntegral W ρ ψ f (F + F') n X v u s =
      quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s +
        quarkGluonQuarkLinkIntegral W ρ ψ f F' n X v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, quarkGluonQuarkTrilocal_add_fieldStrength,
    intervalIntegral.integral_add (hF _) (hF' _), Finset.sum_add_distrib]

/-- **Hermiticity of the three-parton term.** Complex conjugation exchanges the states, reverses the
link, and replaces the spin insertions and the field strength at the origin by their adjoints. The
overall sign comes from the reversed orientation of the integral along the link. For the insertions
`γ⁰ /n /e_i` of the scalar bilocal, with `e_i` orthogonal to `n`, the spin adjoint is
`-(γ⁰ /n /e_i)`, which compensates this sign. -/
theorem quarkGluonQuarkLinkIntegral_swap {F F' : Lorentz.Vector → Fin 2 → Module.End ℂ C}
    (hF : ∀ i x y, ⟪F' 0 i x, y⟫_ℂ = ⟪x, F 0 i y⟫_ℂ) (n : Lorentz.Vector)
    (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F' n (fun i => chiralAdjoint (X i)) u v (-s) =
      -conj (quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s) := by
  simp only [quarkGluonQuarkLinkIntegral_def, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap (t : ℝ) : conj (quarkGluonQuarkTrilocal W ρ ψ (X i) F f .straight .straight n 0
      (-t • n) 0 ((s - t) • n) i v u) =
      quarkGluonQuarkTrilocal W ρ ψ (chiralAdjoint (X i)) F' f .straight .straight n 0
        (-(t - s) • n) 0 ((-s - (t - s)) • n) i u v := by
    rw [← quarkGluonQuarkTrilocal_swap W ρ ψ _ F f .straight .straight (hF i)]
    congr 2 <;> module
  rw [← intervalIntegral.intervalIntegral_conj]
  simp only [hswap]
  rw [← intervalIntegral.integral_symm,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ
      (chiralAdjoint (X i)) F' f .straight .straight n 0 (-t • n) 0 ((-s - t) • n) i u v),
    sub_self, zero_sub]

/-- Gauge invariance of the three-parton term. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (X : Fin 2 → Module.End ℂ Dirac) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) f
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) n X v u s =
      quarkGluonQuarkLinkIntegral W ρ ψ f F n X v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, quarkGluonQuarkTrilocal_gaugeLink_smul]

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  (v u : MomentumEigenstate T p) {τ : Lorentz.Vector → C ≃ₗᵢ[ℂ] C} {W ρ ψ f}

/-- Along any rescaling `c n₀` of the light-front direction `n₀ = ofLightFront 0 1 0`, `c` times the
three-parton term integrates the light-cone profile whose Fourier transform is the
quark-gluon-quark correlator `F(x₁, x₂)`. The factor `c` is the Jacobian of the position along the
link. The normalized direction `n̂` with `P · n̂ = 1` is such a rescaling when it is proportional to
`n₀`. -/
theorem mul_quarkGluonQuarkLinkIntegral_smul_ofLightFront_eq_sum_integral_lightConeProfile
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (X : Fin 2 → Module.End ℂ Dirac) (c s : ℝ) :
    c * quarkGluonQuarkLinkIntegral W ρ ψ f F (c • ofLightFront 0 1 0) X v.val u.val s =
      ∑ i, ∫ t in (0 : ℝ)..c * s, quarkGluonQuarkLightConeProfile W ρ ψ (X i) F f i v u
        (-t, c * s - t) := by
  rw [quarkGluonQuarkLinkIntegral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := s)
    (fun t => quarkGluonQuarkLightConeProfile W ρ ψ (X i) F f i v u (-t, c * s - t)) c
  rw [mul_zero] at h
  rw [← h, Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e₁ : -t • c • ofLightFront 0 1 0 = -(c * t) • ofLightFront 0 1 0 := by module
  have e₂ : (s - t) • c • ofLightFront 0 1 0 = (c * s - c * t) • ofLightFront 0 1 0 := by module
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_straight, e₁, e₂]

/-- For a translation-covariant link, moving a field strength `A` inserted at the origin of the link
from `-t n` to `(s - t) n` by `t n` inserts the rotated field strength at `t n` in the link from `0`
to `s n`. -/
private theorem insertion_apply_of_covariant {n : Lorentz.Vector}
    (hW : ∀ (t : ℝ) a b, ρ (W (a + t • n) (b + t • n)) = τ (t • n) * ρ (W a b) * (τ (t • n))⁻¹)
    (A : C →L[ℂ] C) (s t : ℝ) (x : C) :
    ρ (W 0 (t • n)) (τ (t • n) (A ((τ (t • n))⁻¹
        (ρ (W (t • n) 0) (ρ (W 0 (s • n)) (τ (t • n) x)))))) =
      τ (t • n) (ρ (W (-t • n) 0) (A (ρ (W 0 ((s - t) • n)) x))) := by
  have h₁ : ρ (W 0 (t • n)) * τ (t • n) = τ (t • n) * ρ (W (-t • n) 0) := by
    have := hW t (-t • n) 0
    rw [neg_smul, neg_add_cancel, zero_add] at this
    rw [this, neg_smul, inv_mul_cancel_right]
  have h₂ : (τ (t • n))⁻¹ * (ρ (W (t • n) 0) * (ρ (W 0 (s • n)) * τ (t • n))) =
      ρ (W 0 ((s - t) • n)) := by
    have h := hW t 0 ((s - t) • n)
    have hl : W (t • n) 0 * W 0 (s • n) = W (t • n) (s • n) := by
      simpa [W.apply_swap_eq_inv 0 (t • n)] using (W.apply_add_smul_add_smul 0 n t s).symm
    have es : (s - t) • n + t • n = s • n := by module
    rw [zero_add, es] at h
    rw [← mul_assoc (ρ _), ← map_mul, hl, h, inv_mul_cancel_right, inv_mul_cancel_left]
  have h₂' := LinearIsometryEquiv.congr_fun h₂ x
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at h₂'
  rw [h₂']
  simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply] using
    LinearIsometryEquiv.congr_fun h₁ _

/-- The integrand of the variation of the link along `e`, transported from the origin along `n`, and
the functional `Λ` that pairs an insertion at the origin of the link with the two fields. The
functional takes the integrand to minus the quark-gluon-quark trilocal. -/
private theorem exists_linkInsertion [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2}
    (X : Module.End ℂ Dirac)
    (hbra : ∀ (t : ℝ) z ℓ,
      ψ f (z + t • n) (T (Multiplicative.ofAdd (t • n)) v.val) ℓ = τ (t • n) (ψ f z v.val ℓ))
    (hket : ∀ (t : ℝ) z ℓ,
      ψ f (z + t • n) (T (Multiplicative.ofAdd (t • n)) u.val) ℓ = τ (t • n) (ψ f z u.val ℓ))
    (hW : ∀ (t : ℝ) a b x, ρ (W (a + t • n) (b + t • n)) (τ (t • n) x) = τ (t • n) (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0) (s : ℝ) :
    ∃ (E : ℝ → C →L[ℂ] C) (Λ : (C →L[ℂ] C) →L[ℂ] ℂ),
      (∀ t, W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e (E t)
        (0 + t • n)) ∧
      IntervalIntegrable (fun t => ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
        (W 0 (0 + t • n)) * E t * ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
          (W (0 + t • n) 0)) volume 0 s ∧
      (∀ R : C →L[ℂ] C, pairing X (R.toLinearMap ∘ₗ (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap)
        (ψ f 0 v.val) (ψ f (s • n) u.val) = Λ R) ∧
      ∀ t : ℝ, quarkGluonQuarkTrilocal W ρ ψ X (fun z i => (F z i).toLinearMap) f .straight
          .straight n 0 (-t • n) 0 ((s - t) • n) i v.val u.val =
        -Λ (((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) (W 0 (0 + t • n)) * E t *
          ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) (W (0 + t • n) 0)) := by
  let J : (C ≃ₗᵢ[ℂ] C) →* (C →L[ℂ] C) := continuousLinearMapOfClassMonoidHom
  have hJ (g : C ≃ₗᵢ[ℂ] C) : J g = (g : C →L[ℂ] C) := by
    ext
    simp [J]
  have hW' (t : ℝ) (a b : Lorentz.Vector) :
      ρ (W (a + t • n) (b + t • n)) = τ (t • n) * ρ (W a b) * (τ (t • n))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext x
    simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply] using hW t a b x
  let E (t : ℝ) : C →L[ℂ] C := J (τ (t • n)) * -F 0 i * J (τ (t • n))⁻¹
  have hE (t : ℝ) : W.HasFieldStrengthAt (J.comp ρ) n e (E t) (0 + t • n) := by
    simpa only [← map_inv, J.coe_toHomUnits] using hF.translate (J.toHomUnits (τ (t • n)))
      fun a b => by simp only [J, MonoidHom.comp_apply, hW', map_mul, ← map_inv,
        MonoidHom.coe_toHomUnits]
  have hb (t : ℝ) : ‖(J.comp ρ) (W 0 (0 + t • n)) * E t * (J.comp ρ) (W (0 + t • n) 0)‖ ≤
      ‖F 0 i‖ := by
    simp only [E, MonoidHom.comp_apply, hJ,
      ContinuousLinearMap.opNorm_mul_linearIsometryEquiv,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_mul, norm_neg, le_refl]
  let Λ : (C →L[ℂ] C) →L[ℂ] ℂ := ∑ k, (innerSL ℂ (ψ f 0 v.val (chiralBasis.coord k))) ∘L
    ContinuousLinearMap.apply ℂ C
      (ρ (W 0 (s • n)) (ψ f (s • n) u.val (chiralBasis.coord k ∘ₗ X)))
  have hΛ (R : C →L[ℂ] C) : pairing X
      (R.toLinearMap ∘ₗ (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap) (ψ f 0 v.val)
        (ψ f (s • n) u.val) = Λ R := by
    simp [pairing_eq_sum, Λ, sum_apply]
  refine ⟨E, Λ, hE, TMD.GaugeLink.intervalIntegrable_mul_mul_of_hasFieldStrengthAt
    (fun t _ => hE t) fun t _ => hb t, hΛ, fun t => ?_⟩
  -- Translate the trilocal by `t n`, which moves the field strength from the origin to `t n`.
  have ht := GPD.quarkBilocalOfOperator_add_add ψ X f v u (τ (t • n)).toLinearIsometry
    (M := (ρ (W (-t • n) 0)).toLinearEquiv.toLinearMap ∘ₗ (F 0 i).toLinearMap ∘ₗ
      (ρ (W 0 ((s - t) • n))).toLinearEquiv.toLinearMap)
    (M' := -((((J.comp ρ) (W 0 (0 + t • n)) * E t * (J.comp ρ) (W (0 + t • n) 0)).toLinearMap) ∘ₗ
      (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap)) (-t • n) ((s - t) • n) (t • n)
    (fun x => by simpa [E, J] using insertion_apply_of_covariant hW' (F 0 i) s t x)
    (hbra t _) (hket t _)
  have ea : -t • n + t • n = 0 := by module
  have eb : (s - t) • n + t • n = s • n := by module
  rw [ea, eb] at ht
  simp only [quarkGluonQuarkTrilocal_straight, ← ht, ← hΛ]
  simp [J, pairing_eq_sum, GPD.quarkBilocalOfOperator_def]

/-- **The three-parton integrand is integrable along the link.** Between states of equal momentum,
if the field on both states and the link are covariant under the translations along `n`, up to a
unitary colour rotation `τ`, and `-F 0 i` is the field strength of the link at the origin in the
plane of `n` and some direction `e`, then the quark-gluon-quark trilocal is interval integrable in
the position of the field strength. This is the hypothesis of
`quarkGluonQuarkLinkIntegral_add_spin` and `quarkGluonQuarkLinkIntegral_add_fieldStrength`. -/
theorem intervalIntegrable_quarkGluonQuarkTrilocal_of_hasFieldStrengthAt [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2}
    (X : Module.End ℂ Dirac)
    (hbra : ∀ (t : ℝ) z ℓ,
      ψ f (z + t • n) (T (Multiplicative.ofAdd (t • n)) v.val) ℓ = τ (t • n) (ψ f z v.val ℓ))
    (hket : ∀ (t : ℝ) z ℓ,
      ψ f (z + t • n) (T (Multiplicative.ofAdd (t • n)) u.val) ℓ = τ (t • n) (ψ f z u.val ℓ))
    (hW : ∀ (t : ℝ) a b x, ρ (W (a + t • n) (b + t • n)) (τ (t • n) x) = τ (t • n) (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0) (s : ℝ) :
    IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ X
      (fun z i => (F z i).toLinearMap) f .straight .straight n 0 (-t • n) 0 ((s - t) • n) i
        v.val u.val) volume 0 s := by
  obtain ⟨E, Λ, -, hi, -, ht⟩ := exists_linkInsertion v u X hbra hket hW hF s
  simp only [ht]
  exact (intervalIntegrable_iff.2 (Λ.integrable_comp (intervalIntegrable_iff.1 hi))).neg

/-- The variation of the link between two states of equal momentum is the quark-gluon-quark
trilocal integrated over the position of the field strength. -/
private theorem exists_hasDerivAt_parallelogramLink_pairing_eq [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2}
    (X : Module.End ℂ Dirac)
    (hbra : ∀ (t : ℝ) z ℓ,
      ψ f (z + t • n) (T (Multiplicative.ofAdd (t • n)) v.val) ℓ = τ (t • n) (ψ f z v.val ℓ))
    (hket : ∀ (t : ℝ) z ℓ,
      ψ f (z + t • n) (T (Multiplicative.ofAdd (t • n)) u.val) ℓ = τ (t • n) (ψ f z u.val ℓ))
    (hW : ∀ (t : ℝ) a b x, ρ (W (a + t • n) (b + t • n)) (τ (t • n) x) = τ (t • n) (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0) (s : ℝ) :
    ∃ R : C →L[ℂ] C,
      HasDerivAt (fun r : ℝ => ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
        (W.parallelogramLink 0 (s • n) (r • e))) R 0 ∧
      pairing X (R.toLinearMap ∘ₗ (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap) (ψ f 0 v.val)
        (ψ f (s • n) u.val) = -(Complex.I * ∫ t in (0 : ℝ)..s,
          quarkGluonQuarkTrilocal W ρ ψ X (fun z i => (F z i).toLinearMap) f .straight .straight n 0
            (-t • n) 0 ((s - t) • n) i v.val u.val) := by
  obtain ⟨E, Λ, hE, hi, hΛ, ht⟩ := exists_linkInsertion v u X hbra hket hW hF s
  refine ⟨_, TMD.GaugeLink.hasDerivAt_parallelogramLink (fun t _ => hE t) hi, ?_⟩
  simp only [hΛ, map_smul, ← Λ.intervalIntegral_comp_comm hi, ht, intervalIntegral.integral_neg,
    smul_eq_mul, mul_neg, neg_neg]

/-- The covariant derivatives of the two fields along a direction `e` combine into a total
derivative, which vanishes between states of equal momentum, and the variation of the link. -/
private theorem pairing_add_pairing_eq_I_mul_integral [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2} {s : ℝ}
    {Dv Du : QuarkSpinor C} (X : Module.End ℂ Dirac)
    {S : Submodule ℝ Lorentz.Vector} (hn : n ∈ S) (he : e ∈ S)
    (hbra : ∀ c ∈ S, ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ c (ψ f z v.val ℓ))
    (hket : ∀ c ∈ S, ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ c (ψ f z u.val ℓ))
    (hW : ∀ c ∈ S, ∀ a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0)
    (hDv : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W 0 (0 + r • e)) (ψ f (0 + r • e) v.val ℓ)) (Dv ℓ) 0)
    (hDu : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W (s • n) (s • n + r • e))
      (ψ f (s • n + r • e) u.val ℓ)) (Du ℓ) 0) :
    pairing X (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap (ψ f 0 v.val) Du +
      pairing X (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap Dv (ψ f (s • n) u.val) =
      Complex.I * ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ X
        (fun z i => (F z i).toLinearMap) f .straight .straight n 0 (-t • n) 0 ((s - t) • n) i
          v.val u.val := by
  obtain ⟨R, hR, hRe⟩ := exists_hasDerivAt_parallelogramLink_pairing_eq v u X
    (fun t => hbra _ (S.smul_mem t hn)) (fun t => hket _ (S.smul_mem t hn))
    (fun t => hW _ (S.smul_mem t hn)) hF s
  have h := pairing_add_pairing_eq_neg W ρ (a := 0) (w := s • n) (e := e)
    (χ := fun z => ψ f z v.val) (φ := fun z => ψ f z u.val) hDv
    (by simpa only [zero_add] using hDu) hR X (fun r => by
      simp only [← quarkBilocal_eq_pairing]
      exact GPD.quarkBilocal_add_add W ρ ψ X f v u (τ (r • e)).toLinearIsometry _ _ _
        (hW _ (S.smul_mem r he) _ _) (hbra _ (S.smul_mem r he) _) (hket _ (S.smul_mem r he) _))
  simp only [zero_add] at h
  exact h.trans (by rw [hRe, neg_neg])

/-- The bilocal with one covariant derivative on the ket field is the pairing with the derivative of
the transported field. -/
private theorem quarkBilocalCovariantDeriv_one_eq_pairing {a b w : Lorentz.Vector} {v u : H}
    {D : QuarkSpinor C}
    (hD : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W b (b + r • w)) (ψ f (b + r • w) u ℓ)) (D ℓ) 0)
    (X : Module.End ℂ Dirac) :
    GPD.quarkBilocalCovariantDeriv W ρ ψ X f w a b v u 1 =
      pairing X (ρ (W a b)).toLinearEquiv.toLinearMap (ψ f a v) D := by
  simp only [GPD.quarkBilocalCovariantDeriv_one_eq_sum_inner W ρ ψ X f a v hD, pairing_eq_sum,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]

/-- **The covariant derivatives of the two fields of a bilocal add up to a field-strength
insertion.** Between states of equal momentum, the covariant derivative along `e` of the ket field
at `s n`, plus that of the bra field at the origin, is `i` times the integral of the
quark-gluon-quark trilocal over the position of the field strength on the link. The derivative of
the bra field is the conjugate of a ket derivative in the bilocal with the two states exchanged.

The field on the two states and the link are covariant under the translations in the span of `n` and
`e`, up to a unitary colour rotation `τ`. The spin insertion `X` and the vectors `n` and `e` are
arbitrary. `Dv` and `Du` are the derivatives of the transported fields, and `F 0 i` is `-g F(n, e)`
for the field strength of the link at the origin, which is `g F^{+i}` when `n = L.nMinus` and `e` is
the transverse frame vector `e_i`. -/
theorem quarkBilocalCovariantDeriv_add_conj_eq_I_mul_integral [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2} {s : ℝ}
    {Dv Du : QuarkSpinor C} (X : Module.End ℂ Dirac)
    (hbra : ∀ c ∈ Submodule.span ℝ {n, e}, ∀ z ℓ,
      ψ f (z + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ c (ψ f z v.val ℓ))
    (hket : ∀ c ∈ Submodule.span ℝ {n, e}, ∀ z ℓ,
      ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ c (ψ f z u.val ℓ))
    (hW : ∀ c ∈ Submodule.span ℝ {n, e}, ∀ a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0)
    (hDv : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W 0 (0 + r • e)) (ψ f (0 + r • e) v.val ℓ)) (Dv ℓ) 0)
    (hDu : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W (s • n) (s • n + r • e))
      (ψ f (s • n + r • e) u.val ℓ)) (Du ℓ) 0) :
    GPD.quarkBilocalCovariantDeriv W ρ ψ X f e 0 (s • n) v.val u.val 1 +
        conj (GPD.quarkBilocalCovariantDeriv W ρ ψ (chiralAdjoint X) f e (s • n) 0 u.val v.val 1) =
      Complex.I * ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ X
        (fun z i => (F z i).toLinearMap) f .straight .straight n 0 (-t • n) 0 ((s - t) • n) i
          v.val u.val := by
  rw [← pairing_add_pairing_eq_I_mul_integral v u X
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) hbra hket hW hF hDv hDu,
    quarkBilocalCovariantDeriv_one_eq_pairing hDu, quarkBilocalCovariantDeriv_one_eq_pairing hDv,
    conj_pairing, ← W.apply_swap_eq_inv (s • n) 0,
    Module.End.chiralAdjoint_chiralAdjoint]

variable {L}

/-- The transverse Dirac operators acting on the two fields of the scalar bilocal combine into minus
the three-parton term. `Dv` and `Du` are the transverse covariant derivatives of the fields. -/
private theorem transverseDirac_add_conj_eq_neg_linkIntegral [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {e : Fin 2 → Lorentz.Vector} {s : ℝ}
    {Dv Du : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C}
    (he : ∀ i, e i ∈ L.transverse) (hee : ∀ i j, ⟪e i, e j⟫ₘ = if i = j then -1 else 0)
    (hbra : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i},
      ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ c (ψ f z v.val ℓ))
    (hket : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i},
      ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ c (ψ f z u.val ℓ))
    (hW : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i}, ∀ a b x,
      ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : ∀ i, W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
      L.nMinus (e i) (-F 0 i) 0)
    (hDv : ∀ w ∈ L.transverse, ∀ ℓ,
      HasDerivAt (fun r : ℝ => ρ (W 0 (0 + r • w)) (ψ f (0 + r • w) v.val ℓ)) (Dv w ℓ) 0)
    (hDu : ∀ w ∈ L.transverse, ∀ ℓ,
      HasDerivAt (fun r : ℝ => ρ (W (s • L.nMinus) (s • L.nMinus + r • w))
        (ψ f (s • L.nMinus + r • w) u.val ℓ)) (Du w ℓ) 0) :
    quarkBilocalTransverseDirac L W ρ ψ (gamma (Sum.inl 0)) f 0 (s • L.nMinus) v.val u.val +
        conj (quarkBilocalTransverseDirac L W ρ ψ (gamma (Sum.inl 0)) f (s • L.nMinus) 0
          u.val v.val) =
      -quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap) L.nMinus
        (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i)) v.val u.val s := by
  have hT (i : Fin 2) := quarkBilocalCovariantDeriv_add_conj_eq_I_mul_integral v u (s := s)
    (vectorSpinInsertion L.nMinus * gammaMatrix (e i)) (hbra i) (hket i) (hW i) (hF i)
    (hDv _ (he i)) (hDu _ (he i))
  have hX (i : Fin 2) : gamma (Sum.inl 0) * (gammaMatrix (e i) * gammaMatrix L.nMinus) =
      (-1 : ℂ) • (vectorSpinInsertion L.nMinus * gammaMatrix (e i)) := by
    rw [neg_one_smul, ← vectorSpinInsertion_mul_gammaMatrix_eq_neg_of_minkowskiProduct_eq_zero
      (by simp [Lorentz.Vector.minkowskiProduct_symm (e i), (L.mem_transverse_iff.1 (he i)).1]),
      vectorSpinInsertion_apply, mul_assoc]
  have hX' (i : Fin 2) : gamma (Sum.inl 0) * (gammaMatrix (e i) * gammaMatrix L.nMinus) =
      chiralAdjoint (vectorSpinInsertion L.nMinus * gammaMatrix (e i)) := by
    rw [chiralAdjoint_vectorSpinInsertion_mul_gammaMatrix, vectorSpinInsertion_apply, mul_assoc]
  have hTu := quarkBilocalTransverseDirac_eq_neg_I_mul_sum L W ρ ψ (gamma (Sum.inl 0)) f he hee
    (a := 0) v.val hDu
  have hTv := quarkBilocalTransverseDirac_eq_neg_I_mul_sum L W ρ ψ (gamma (Sum.inl 0)) f he hee
    (a := s • L.nMinus) u.val hDv
  simp only [hX, GPD.quarkBilocalCovariantDeriv_smul_spin] at hTu
  simp only [hX'] at hTv
  simp only [hTu, hTv, map_neg, map_mul, map_sum, Complex.conj_I, neg_mul, one_mul, mul_neg,
    Finset.sum_neg_distrib, neg_neg, ← mul_add, ← Finset.sum_add_distrib, hT, ← Finset.mul_sum,
    ← mul_assoc, Complex.I_mul_I, quarkGluonQuarkLinkIntegral_def]

/-- **The equation of motion of the scalar bilocal in position space.** Between states of equal
momentum, the derivative of `⟨v| ψ‾(0) 𝒲 ψ(s n) |u⟩` along the link is `-i m` times the vector
bilocal plus `i/2` times the three-parton term. The field and the link are covariant under the
translations in the span of `n` and `e i`, for each `i`, up to a unitary colour rotation `τ`, the
field satisfies the Dirac equation at the origin on both states, `F 0 i` is the field strength
`g F^{+i}` of the link at the origin, and `e` is an orthonormal frame of the transverse plane. -/
theorem hasDerivAt_quarkBilocal_gamma_inl_zero [CompleteSpace C] {m : ℝ}
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {e : Fin 2 → Lorentz.Vector}
    (he : ∀ i, e i ∈ L.transverse) (hee : ∀ i j, ⟪e i, e j⟫ₘ = if i = j then -1 else 0)
    (hbra : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i},
      ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ c (ψ f z v.val ℓ))
    (hket : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i},
      ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ c (ψ f z u.val ℓ))
    (hW : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i}, ∀ a b x,
      ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : ∀ i, W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
      L.nMinus (e i) (-F 0 i) 0)
    (hv : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z v.val) 0)
    (hu : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val) 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ => GPD.quarkBilocal W ρ ψ (gamma (Sum.inl 0)) f 0 (s • L.nMinus)
      v.val u.val)
      (-(Complex.I * m) * GPD.quarkBilocal W ρ ψ (vectorSpinInsertion L.nMinus) f 0
          (s • L.nMinus) v.val u.val +
        Complex.I / 2 * quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap)
          L.nMinus (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i))
            v.val u.val s) s := by
  have hsn (t : ℝ) : t • L.nMinus ∈ Submodule.span ℝ {L.nMinus, e 0} :=
    Submodule.smul_mem _ t (Submodule.subset_span (by simp))
  have hs0 : s • L.nMinus + -s • L.nMinus = 0 := by module
  have hus : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val) (s • L.nMinus) := by
    simpa only [zero_add] using hu.translate_of_momentumEigenstate (c := s • L.nMinus)
      (continuousLinearMapOfClassMonoidHom (R := ℂ) (τ (s • L.nMinus)))
      (by simpa using hket 0 _ (hsn s)) (by simpa using hW 0 _ (hsn s))
  obtain ⟨Du, hDu, -⟩ := satisfiesDiracEquationAt_iff.1 hus
  obtain ⟨Dv, hDv, -⟩ := satisfiesDiracEquationAt_iff.1 hv
  -- The Dirac equation on the ket field differentiates the bilocal of `γ⁰ P₋`.
  have h₁ := hasDerivAt_quarkBilocal_mul_badProjector L W ρ m ψ (gamma (Sum.inl 0)) f (x := 0)
    (t := s) v.val (u := u.val) (by simpa only [zero_add] using hus)
  -- On the bra field, with the states exchanged, it differentiates the bilocal of `γ⁰ P₊`.
  have h₂ := hasDerivAt_quarkBilocal_mul_badProjector L W ρ m ψ (gamma (Sum.inl 0)) f
    (x := s • L.nMinus) (t := -s) u.val (u := v.val) (by simpa only [hs0] using hv)
  have h₂' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (h₂.scomp s (hasDerivAt_neg s))
  have hgood (r : ℝ) : GPD.quarkBilocal W ρ ψ (gamma (Sum.inl 0) * L.goodProjector) f 0
      (r • L.nMinus) v.val u.val = conj (GPD.quarkBilocal W ρ ψ (gamma (Sum.inl 0) * L.badProjector)
        f (s • L.nMinus) (s • L.nMinus + -r • L.nMinus) u.val v.val) := by
    rw [← GPD.quarkBilocal_swap, L.chiralAdjoint_gamma_inl_zero_mul_badProjector,
      ← GPD.quarkBilocal_add_add W ρ ψ _ f v u (τ ((s - r) • L.nMinus)).toLinearIsometry 0
        (r • L.nMinus) ((s - r) • L.nMinus) (hW 0 _ (hsn _) _ _)
        (hbra 0 _ (hsn _) _) (hket 0 _ (hsn _) _)]
    congr 1 <;> module
  have hD := transverseDirac_add_conj_eq_neg_linkIntegral v u he hee hbra hket hW hF
    (fun w _ => hDv w) fun w _ => hDu w
  have hV := GPD.quarkBilocal_swap W ρ ψ (vectorSpinInsertion L.nMinus) f (s • L.nMinus) 0
    u.val v.val
  rw [chiralAdjoint_vectorSpinInsertion] at hV
  refine ((h₁.fun_add h₂').congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
  · simp only [hs0, zero_add, ← vectorSpinInsertion_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, map_neg,
      map_mul, map_add, map_one, ← hV, mul_inv, Complex.inv_I, map_inv₀, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    linear_combination (-Complex.I / 2) * hD
  · simp only [zero_add, Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ← hgood, ← GPD.quarkBilocal_add_spin, ← mul_add, L.badProjector_add_goodProjector, mul_one]

/-- **The scalar equation-of-motion relation for weak profiles.** If the representative `DS` of the
scalar profile satisfies the position-space equation of motion `DS' = -i m DV + (i/2) DG` in the
sense of distributions, then the scalar correlator times `x` is `m` times the vector correlator
minus half the transform of `DG`. The profiles need not be differentiable, `DG` need not be a
function, and the two momenta may differ. -/
theorem smulLeftCLM_quarkCorrelator_gamma_inl_zero_of_derivCLM_eq {M m : ℝ}
    (K : GPD.OffForwardKinematics 3 M) (v : MomentumEigenstate T K.pPrime)
    (u : MomentumEigenstate T K.p) {DS DV DG : 𝓢'(ℝ, ℂ)}
    (hS : IsRepresentedBy DS (GPD.quarkLightConeProfile W ρ ψ (gamma (Sum.inl 0)) f K v u))
    (hV : IsRepresentedBy DV (GPD.quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u))
    (h : TemperedDistribution.derivCLM ℂ DS = -(Complex.I * m) • DV + (Complex.I / 2) • DG) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
        (GPD.quarkCorrelator W ρ ψ (gamma (Sum.inl 0)) f K v u DS hS) =
      (m : ℂ) • GPD.quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
          f K v u DV hV -
        (2 : ℂ)⁻¹ • temperedMomentumFractionFourier DG := by
  rw [GPD.smulLeftCLM_quarkCorrelator_of_derivCLM_eq W ρ ψ _ f K v u hS hV h]
  ext φ
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  linear_combination ((2 : ℂ)⁻¹ * temperedMomentumFractionFourier DG φ -
    m * GPD.quarkCorrelator W ρ ψ _ f K v u DV hV φ) * Complex.I_mul_I

section Forward

variable [CompleteSpace C] {M m : ℝ} (K : GPD.OffForwardKinematics 3 M) (hK : K.pPrime = K.p)
  (hL : L.nMinus = K.normalizedLightConeDirection)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)
  {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {e : Fin 2 → Lorentz.Vector}
  (he : ∀ i, e i ∈ L.transverse) (hee : ∀ i j, ⟪e i, e j⟫ₘ = if i = j then -1 else 0)
  (hbra : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i},
    ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ c (ψ f z v.val ℓ))
  (hket : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i},
    ∀ z ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ c (ψ f z u.val ℓ))
  (hW : ∀ i, ∀ c ∈ Submodule.span ℝ {L.nMinus, e i}, ∀ a b x,
    ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
  (hF : ∀ i, W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
    L.nMinus (e i) (-F 0 i) 0)
  (hv : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z v.val) 0)
  (hu : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val) 0)

include hK hL he hee hbra hket hW hF hv hu

/-- The equation of motion of the scalar bilocal, `hasDerivAt_quarkBilocal_gamma_inl_zero`, for the
light-cone profiles of a forward matrix element. The light-cone basis `L` is chosen with `L.nMinus`
equal to the normalized direction `n̂`, `P · n̂ = 1`, of the kinematics `K`. The other hypotheses
are those of the position-space theorem. -/
theorem hasDerivAt_quarkLightConeProfile_gamma_inl_zero (s : ℝ) :
    HasDerivAt (GPD.quarkLightConeProfile W ρ ψ (gamma (Sum.inl 0)) f K v u)
      (-(Complex.I * m) * GPD.quarkLightConeProfile W ρ ψ
        (vectorSpinInsertion K.normalizedLightConeDirection) f K v u s +
          Complex.I / 2 * quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap)
            L.nMinus (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i))
              v.val u.val s) s := by
  have hprof (X : Module.End ℂ Dirac) (s : ℝ) : GPD.quarkLightConeProfile W ρ ψ X f K v u s =
      GPD.quarkBilocal W ρ ψ X f 0 (s • L.nMinus) v.val u.val := by
    have hc (t : ℝ) : t • K.normalizedLightConeDirection ∈ Submodule.span ℝ {L.nMinus, e 0} :=
      Submodule.smul_mem _ t (Submodule.subset_span (by simp [hL]))
    rw [hL, GPD.quarkLightConeProfile_eq_exp_mul_quarkBilocal W ρ ψ X f K v u
      (fun t => (τ (t • K.normalizedLightConeDirection)).toLinearIsometry)
      (fun t => hW 0 _ (hc t)) (fun t => hbra 0 _ (hc t)) (fun t => hket 0 _ (hc t)),
      K.skewness_eq_zero_of_p_eq_pPrime hK.symm]
    simp
  rw [funext (hprof _), hprof, ← hL]
  simpa only [MomentumEigenstate.val_cast] using
    hasDerivAt_quarkBilocal_gamma_inl_zero (v.cast hK) u he hee
      (by simpa only [MomentumEigenstate.val_cast] using hbra) hket hW hF
      (by simpa only [MomentumEigenstate.val_cast] using hv) hu s

/-- **The equation-of-motion relation for the scalar correlator**, `x M e(x) = m f₁(x) - ½ 𝒢(x)`,
as an equality of tempered distributions in the momentum fraction. In the forward limit the
scalar correlator times `x` is the quark mass times the vector correlator, minus half the transform
`𝒢`, with measure `ds/(4π)`, of the three-parton term `quarkGluonQuarkLinkIntegral` with spin
insertions `γ⁰ /n /e_i`.

The light-cone basis `L` is chosen with `n = L.nMinus` equal to the normalized direction `n̂`,
`P · n̂ = 1`, of the kinematics `K`. The field and the link are covariant under the translations in
the span of `n` and `e i`, for each `i`, up to a unitary colour rotation `τ`. The field satisfies
the Dirac equation at the origin on both states, `F 0 i` is the field strength `g F^{+i}` of the
link at the origin, and `e` is an orthonormal frame of the transverse plane. The scalar profile, the
vector profile and the three-parton term have tempered representatives `DS`, `DV` and `DG`. -/
theorem smulLeftCLM_quarkCorrelator_gamma_inl_zero {DS DV DG : 𝓢'(ℝ, ℂ)}
    (hS : IsRepresentedBy DS (GPD.quarkLightConeProfile W ρ ψ (gamma (Sum.inl 0)) f K v u))
    (hV : IsRepresentedBy DV (GPD.quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u))
    (hG : IsRepresentedBy DG (quarkGluonQuarkLinkIntegral W ρ ψ f
      (fun z i => (F z i).toLinearMap) L.nMinus
        (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i)) v.val u.val)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
        (GPD.quarkCorrelator W ρ ψ (gamma (Sum.inl 0)) f K v u DS hS) =
      (m : ℂ) • GPD.quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
          f K v u DV hV -
        (2 : ℂ)⁻¹ • temperedMomentumFractionFourier DG := by
  have hVG := (hV.const_smul (-(Complex.I * m))).add (hG.const_smul (Complex.I / 2))
  exact smulLeftCLM_quarkCorrelator_gamma_inl_zero_of_derivCLM_eq K v u hS hV
    ((hS.derivCLM
      (hasDerivAt_quarkLightConeProfile_gamma_inl_zero K hK hL v u he hee hbra hket hW hF hv hu)
      hVG.integrable_smul).unique hVG)

/-- The equation-of-motion relation `smulLeftCLM_quarkCorrelator_gamma_inl_zero` tested against a
Schwartz function `φ`. The three-parton term is only assumed to be integrable against Schwartz
functions; its tempered representative then exists by the equation of motion. -/
theorem smulLeftCLM_quarkCorrelator_gamma_inl_zero_apply {DS DV : 𝓢'(ℝ, ℂ)}
    (hS : IsRepresentedBy DS (GPD.quarkLightConeProfile W ρ ψ (gamma (Sum.inl 0)) f K v u))
    (hV : IsRepresentedBy DV (GPD.quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u))
    (hG : ∀ φ : 𝓢(ℝ, ℂ), Integrable fun s => φ s * quarkGluonQuarkLinkIntegral W ρ ψ f
      (fun z i => (F z i).toLinearMap) L.nMinus
        (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i)) v.val u.val s) (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
        (GPD.quarkCorrelator W ρ ψ (gamma (Sum.inl 0)) f K v u DS hS) φ =
      m * GPD.quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K v u
          DV hV φ -
        (8 * (Real.pi : ℂ))⁻¹ * ∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap) L.nMinus
            (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i)) v.val u.val s := by
  have hD := hS.derivCLM
    (hasDerivAt_quarkLightConeProfile_gamma_inl_zero K hK hL v u he hee hbra hket hW hF hv hu)
    fun χ => (((hV.integrable_smul χ).const_mul (-(Complex.I * m))).add
      ((hG χ).const_mul (Complex.I / 2))).congr (.of_forall fun s => by
        simp only [Pi.add_apply, smul_eq_mul]
        ring)
  have hDG : IsRepresentedBy
      (-(2 * Complex.I) • (TemperedDistribution.derivCLM ℂ DS + (Complex.I * m) • DV))
      (quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap) L.nMinus
        (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i)) v.val u.val) := by
    convert (hD.add (hV.const_smul (Complex.I * m))).const_smul (-(2 * Complex.I)) using 1
    funext s
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap)
      L.nMinus (fun i => vectorSpinInsertion L.nMinus * gammaMatrix (e i)) v.val u.val s *
        Complex.I_mul_I
  rw [smulLeftCLM_quarkCorrelator_gamma_inl_zero K hK hL v u he hee hbra hket hW hF hv hu hS hV hDG,
    sub_apply, smul_apply, smul_apply, temperedMomentumFractionFourier_apply_of_isRepresentedBy hDG,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv]
  norm_num [← mul_assoc]

end Forward

end EpsilonEridani.Particles.Parton.HigherTwist
