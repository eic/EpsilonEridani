/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Collinear
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.SoftHadronVertex
import EpsilonEridani.Mathematics.MeasureTheory.Integral.ProdExtensions

/-!
# Hadronic factorisation from partonic factorisation

In a hard process on a hadron, the hadron emits a parton of flavour `j`, virtuality `k²` and
transverse momentum `kT`, and the parton takes part in the hard scattering. The hadronic observable
is the integral over `j`, `k²` and `kT` of the observable on that parton, weighted with the square
of the vertex by which the hadron couples to it. This module proves that collinear factorisation
passes through the integral. If the observable on a parton factorises with coefficient functionals
`C` and a remainder suppressed by a power of `μ / Q`, where `μ² = |k²| + kT²` is the scale of the
off-shell parton, uniformly in the parton, and if the vertex is cut off at a hadronic scale `Λ`,
then the hadronic observable factorises with the *same* coefficient functionals and a remainder
suppressed by the same power of `Λ / Q`. The hadronic density is the density of a parton in the
off-shell parton, integrated with the same weight. The hadron enters the coefficient functionals
nowhere.

Two further conditions are hypotheses of the theorem. The integral defining the hadronic observable
must converge for large `Q`, and each coefficient functional must commute with the integral defining
the hadronic densities. The second is a property of the coefficient functional together with the
densities, `CoefficientFunctional.CommutesWithIntegral`, which is proved there for the Born term,
regular kernels and plus distributions.

The vertex must fall off fast enough for the weight to have a moment of order `p` in the parton
scale. With the vertex bounded by the cutoff to the power `N` (`SoftHadronVertex`) it is enough that
`p < 4 (N - 1)`. For the remainder power `p = 2` of inclusive deep-inelastic scattering this holds
for every `N ≥ 2`, and `N = 2` is also the least power for which the square of the cutoff is
integrable over virtuality and transverse momentum
(`integrable_prod_hadronVertexCutoff_pow_sq_iff`).

## Main definitions

* `PartonState Flavor`: flavour, virtuality and transverse momentum of the struck parton.
* `hadronicConvolution A g x`: the sum over flavours and the integral over virtuality and transverse
  momentum of `A a ⊗ g a` at `x`, with `g a` the momentum-fraction density of the parton state
  `a` in the hadron.

## Main results

* `SoftHadronVertex.approximatesToAllOrders_integral`: **the passage from partons to a hadron, for
  every form of factorisation.** Two series that agree uniformly in the parton state and the vertex
  value agree after integration over the parton states with a vertex cut off at the scale `Λ`, when
  both are integrable over the states for large `Q`.
* `SoftHadronVertex.factorizesToAllOrders`: **hadronic factorisation from partonic
  factorisation**, its case of one collinear momentum fraction, when the hadronic integral
  converges and the coefficient functionals commute with the integral defining the hadronic
  densities.
* `factorizesUniformly_born`: a hard scattering that differs from the Born term by a correction of
  order `μ² / Q²` factorises uniformly in the parton state.
* `SoftHadronVertex.factorizesToAllOrders_born`: the parton model with such a hard scattering and a
  weight for the propagators and the phase space of the parton that is bounded at each momentum
  fraction, for which every hypothesis is verified, for vertices, weight and hard scattering that
  are jointly measurable in virtuality and transverse momentum.

## Implementation notes

The partonic statement is required for every parton state `a` and every value `v : E` of the vertex,
paired with the density `ρ a v` of the momentum fraction that they produce, with a remainder bounded
by `‖v‖ ^ 2`. The norm of `E` therefore records the regularity in the momentum fraction that the
remainder needs. For vertices valued in the bounded continuous functions of the momentum fraction,
with `ρ a v ξ = ‖v ξ‖ ^ 2`, it is the supremum norm, which suffices when the remainder is a measure
in the momentum fraction. A remainder containing plus distributions needs a norm that controls a
Lipschitz constant as well. The dependence of `ρ` on the state leaves room for propagators,
phase-space factors and spin traces, so that `V` can be the amputated vertex.

The densities `D l i a` of a parton in the off-shell parton `a` may depend on the virtuality, and
beyond order zero they do so logarithmically. Only the coefficient functionals are common to all
parton states.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 6
  and 8.
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset.HasAntidiagonal
open scoped BoundedContinuousFunction

namespace EpsilonEridani.QFT.Factorization

open CoefficientFunctional EpsilonEridani.QFT.Factorization.Convolution

variable {Flavor : Type*} [Fintype Flavor]

/-! ## The hadron as an integral over parton states -/

/-- The state of the parton struck in a hadron: its flavour, its virtuality `k²` and its transverse
momentum. -/
abbrev PartonState (Flavor : Type*) : Type _ := Flavor × ℝ × Space 2

variable [MeasurableSpace Flavor]

/-- The convolution at `x` of functionals `A a`, one for each state `a` of the struck parton, with
the momentum-fraction densities `g a` of the parton states in a hadron, summed over flavours and
integrated over virtuality and transverse momentum. With `A a` the observable on the parton it is
the hadronic observable, and with `A a` the density of a parton `i` in the parton `a` it is the
density of `i` in the hadron. The phase-space factors of the integral are part of `g`. -/
def hadronicConvolution (A : PartonState Flavor → CoefficientFunctional)
    (g : PartonState Flavor → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ a, convolve (A a) (g a) x ∂(Measure.count.prod volume)

omit [Fintype Flavor] in
/-- Defining equation of `hadronicConvolution`. -/
theorem hadronicConvolution_def (A : PartonState Flavor → CoefficientFunctional)
    (g : PartonState Flavor → ℝ → ℝ) (x : ℝ) :
    hadronicConvolution A g x = ∫ a, convolve (A a) (g a) x ∂(Measure.count.prod volume) :=
  (rfl)

/-- The hadronic convolution as a sum over flavours of integrals over virtuality and transverse
momentum, when these converge. -/
theorem hadronicConvolution_eq_sum [MeasurableSingletonClass Flavor]
    {A : PartonState Flavor → CoefficientFunctional}
    {g : PartonState Flavor → ℝ → ℝ} {x : ℝ}
    (h : ∀ j, Integrable fun k : ℝ × Space 2 => convolve (A (j, k)) (g (j, k)) x) :
    hadronicConvolution A g x = ∑ j, ∫ k : ℝ × Space 2, convolve (A (j, k)) (g (j, k)) x := by
  rw [hadronicConvolution_def, integral_count_prod h]

section Linear

omit [Fintype Flavor]

variable {A B : PartonState Flavor → CoefficientFunctional} {g : PartonState Flavor → ℝ → ℝ} {x : ℝ}

/-- The hadronic convolution of the zero functionals vanishes. -/
@[simp]
theorem hadronicConvolution_zero (g : PartonState Flavor → ℝ → ℝ) (x : ℝ) :
    hadronicConvolution 0 g x = 0 := by
  simp [hadronicConvolution_def]

/-- Scaling the functionals scales the hadronic convolution. -/
@[simp]
theorem hadronicConvolution_smul (c : ℝ) (A : PartonState Flavor → CoefficientFunctional)
    (g : PartonState Flavor → ℝ → ℝ) (x : ℝ) :
    hadronicConvolution (c • A) g x = c * hadronicConvolution A g x := by
  simp only [hadronicConvolution_def, Pi.smul_apply, convolve_smul, integral_const_mul]

/-- Negating the functionals negates the hadronic convolution. -/
@[simp]
theorem hadronicConvolution_neg (A : PartonState Flavor → CoefficientFunctional)
    (g : PartonState Flavor → ℝ → ℝ) (x : ℝ) :
    hadronicConvolution (-A) g x = -hadronicConvolution A g x := by
  simp only [hadronicConvolution_def, Pi.neg_apply, convolve_neg, integral_neg]

/-- The hadronic convolution is additive in the functionals, when both integrals converge. -/
theorem hadronicConvolution_add
    (hA : Integrable (fun a => convolve (A a) (g a) x) (Measure.count.prod volume))
    (hB : Integrable (fun a => convolve (B a) (g a) x) (Measure.count.prod volume)) :
    hadronicConvolution (A + B) g x = hadronicConvolution A g x + hadronicConvolution B g x := by
  simp only [hadronicConvolution_def, Pi.add_apply, convolve_add, integral_add hA hB]

/-- The hadronic convolution is subtractive in the functionals, when both integrals converge. -/
theorem hadronicConvolution_sub
    (hA : Integrable (fun a => convolve (A a) (g a) x) (Measure.count.prod volume))
    (hB : Integrable (fun a => convolve (B a) (g a) x) (Measure.count.prod volume)) :
    hadronicConvolution (A - B) g x = hadronicConvolution A g x - hadronicConvolution B g x := by
  simp only [hadronicConvolution_def, Pi.sub_apply, convolve_sub, integral_sub hA hB]

/-- For the Born functionals `c a δ(1 - z)` the hadronic convolution at `x ≤ 1` is the integral of
the densities at `x` with weight `c`. -/
@[simp]
theorem hadronicConvolution_deltaAtOne (c : PartonState Flavor → ℝ)
    (g : PartonState Flavor → ℝ → ℝ) (hx : x ≤ 1) :
    hadronicConvolution (fun a => deltaAtOne (c a)) g x =
      ∫ a, c a * g a x ∂(Measure.count.prod volume) := by
  simp only [hadronicConvolution_def, convolve_deltaAtOne _ _ hx]

end Linear

section Born

variable {i : Flavor} {g : PartonState Flavor → ℝ → ℝ} {x : ℝ} (l : ℕ)

omit [Fintype Flavor] [MeasurableSpace Flavor] in
/-- The convolution with the order-`l` density `δᵢⱼ δ(1 - z)` of a parton in a parton, present only
at order zero. -/
private theorem convolve_ite_deltaAtOne_one (P : Prop) [Decidable P] (g : ℝ → ℝ) (hx : x ≤ 1) :
    convolve (if P then deltaAtOne 1 else 0) g x = if P then g x else 0 := by
  split_ifs <;> simp [hx]

variable [DecidableEq Flavor] [MeasurableSingletonClass Flavor]

omit [Fintype Flavor] in
/-- When the density of a parton in a parton is `δᵢⱼ δ(1 - z)` at order zero and vanishes beyond,
its convolutions with the densities `g a` of the parton states are integrable over the states if the
density of flavour `i` at `x` is integrable over virtuality and transverse momentum. -/
theorem integrable_convolve_ite_deltaAtOne [Finite Flavor] (hx : x ≤ 1)
    (hg : Integrable fun k : ℝ × Space 2 => g (i, k) x) :
    Integrable (fun a : PartonState Flavor =>
      convolve (if l = 0 ∧ i = a.1 then deltaAtOne 1 else 0) (g a) x)
      (Measure.count.prod volume) := by
  refine integrable_count_prod_iff.mpr fun j => ?_
  simp only [convolve_ite_deltaAtOne_one _ _ hx]
  split_ifs with h
  exacts [h.2 ▸ hg, integrable_zero _ _ _]

omit [Fintype Flavor] in
/-- When the density of a parton in a parton is `δᵢⱼ δ(1 - z)` at order zero and vanishes beyond,
the density of the parton `i` in the hadron is the integral of `g (i, k)` over virtuality and
transverse momentum at order zero, and vanishes beyond. -/
theorem hadronicConvolution_ite_deltaAtOne [Finite Flavor] (hx : x ≤ 1)
    (hg : Integrable fun k : ℝ × Space 2 => g (i, k) x) :
    hadronicConvolution (fun a => if l = 0 ∧ i = a.1 then deltaAtOne 1 else 0) g x =
      if l = 0 then ∫ k : ℝ × Space 2, g (i, k) x else 0 := by
  cases nonempty_fintype Flavor
  rw [hadronicConvolution_eq_sum
    (integrable_count_prod_iff.mp (integrable_convolve_ite_deltaAtOne l hx hg))]
  simp only [convolve_ite_deltaAtOne_one _ _ hx]
  rcases eq_or_ne l 0 with rfl | hl
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  · simp [hl]

end Born

variable {E : Type*} [SeminormedAddCommGroup E] {V : Flavor → ℝ → Space 2 → E} {N : ℕ} {p Λ : ℝ}

omit [Fintype Flavor] in
/-- **From partons to a hadron, for every form of factorisation.** Let the hadron couple to its
partons through vertices `V j` cut off at the hadronic scale `Λ` with fall-off power `N`. Let the
series `F` and `G`, depending on the state `a` of the parton and the value `v` of the vertex, agree
on `s` up to a remainder of power `p` in the ratio of the scale `√(|k²| + kT²)` of the parton to
`Q`, uniformly in `a` and in `v` up to the factor `‖v‖ ^ 2`. If `0 < p < 4 (N - 1)`, and if `F` and
`G` at the value of the vertex are integrable over the parton states for all large `Q`, then their
integrals over the parton states agree on `s` up to a remainder suppressed by the power `p` of
`Λ / Q`. The kinematic points `s` and the factorised expression `G` are arbitrary. -/
theorem SoftHadronVertex.approximatesToAllOrders_integral [Finite Flavor] {α E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hV : ∀ j, SoftHadronVertex (V j) Λ N) (hp : 0 < p)
    (hpN : p < 4 * ((N : ℝ) - 1)) {s : Set α} {F G : PartonState Flavor × E → ℕ → α → ℝ → E'}
    (hpart : ApproximatesUniformly s F G (fun b => offShellScale b.1.2.1 ‖b.1.2.2‖)
      (fun b => ‖b.2‖ ^ 2) p)
    (hF : ∀ n, ∀ x ∈ s, ∀ᶠ Q in atTop, Integrable
      (fun a : PartonState Flavor => F (a, V a.1 a.2.1 a.2.2) n x Q) (Measure.count.prod volume))
    (hG : ∀ n, ∀ x ∈ s, ∀ᶠ Q in atTop, Integrable
      (fun a : PartonState Flavor => G (a, V a.1 a.2.1 a.2.2) n x Q) (Measure.count.prod volume)) :
    ApproximatesToAllOrders s
      (fun n x Q => ∫ a : PartonState Flavor, F (a, V a.1 a.2.1 a.2.2) n x Q
        ∂(Measure.count.prod volume))
      (fun n x Q => ∫ a : PartonState Flavor, G (a, V a.1 a.2.1 a.2.2) n x Q
        ∂(Measure.count.prod volume)) Λ p := by
  cases nonempty_fintype Flavor
  cases isEmpty_or_nonempty Flavor
  · -- Without flavours both integrals vanish.
    exact .of_eq fun n x _ Q => by simp [Measure.eq_zero_of_isEmpty]
  have hΛ : 0 < Λ := (hV (Classical.arbitrary Flavor)).scale_pos
  choose c hc hb using fun j => (hV j).exists_norm_sq_le
  have hweight (a : PartonState Flavor) : |‖V a.1 a.2.1 a.2.2‖ ^ 2| ≤
      (∑ j, c j) * (hadronVertexCutoff Λ a.2.1 ‖a.2.2‖ ^ N) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (hb a.1 a.2.1 a.2.2).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ a.1)) (sq_nonneg _))
  exact ((hpart.comp fun a : PartonState Flavor => (a, V a.1 a.2.1 a.2.2)).mono_weight
    (fun a => offShellScale_nonneg _ _) hweight).integral (fun a => offShellScale_nonneg _ _) hΛ
    (fun m => (integrable_offShellScale_rpow_mul_one_add_abs_log_pow_mul_hadronVertexCutoff_pow_sq
      hΛ hp hpN m).comp_snd _) hF hG

/-- **Hadronic factorisation from partonic factorisation.** Let the hadron couple to its partons
through vertices `V j` cut off at the hadronic scale `Λ` with fall-off power `N`, and let `ρ a v` be
the momentum-fraction density that the value `v` of the vertex produces for a parton in the state
`a`. Suppose that the observable `A n a Q` on a parton in the state `a` factorises with coefficient
functionals `C` and parton-in-parton densities `D l i a Q`, with a remainder of power `p` in the
ratio of the scale `√(|k²| + kT²)` of the parton to `Q`, uniformly in the state and in the vertex
value `v` up to the factor `‖v‖ ^ 2`. If `0 < p < 4 (N - 1)`, then the hadronic observable
factorises with the same coefficient functionals and with a remainder suppressed by the power `p` of
`Λ / Q`. The hadronic densities are the convolutions `D l i a ⊗ ρ a v`, with `v` the value of the
vertex in the state `a`, integrated over the parton states.

The hypotheses `hA` and `hC` say that the integral defining the hadronic observable converges and
that the coefficient functionals commute with the integral defining the hadronic densities. -/
theorem SoftHadronVertex.factorizesToAllOrders (hV : ∀ j, SoftHadronVertex (V j) Λ N)
    (hp : 0 < p) (hpN : p < 4 * ((N : ℝ) - 1)) {ρ : PartonState Flavor → E → ℝ → ℝ}
    {A : ℕ → PartonState Flavor → ℝ → CoefficientFunctional}
    {D : ℕ → Flavor → PartonState Flavor → ℝ → CoefficientFunctional}
    (hpart : FactorizesUniformly (κ := PartonState Flavor × E)
      (fun b n x Q => convolve (A n b.1 Q) (ρ b.1 b.2) x) C
      (fun b l i y Q => convolve (D l i b.1 Q) (ρ b.1 b.2) y)
      (fun b => offShellScale b.1.2.1 ‖b.1.2.2‖) (fun b => ‖b.2‖ ^ 2) p)
    (hA : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop, Integrable
      (fun a : PartonState Flavor => convolve (A n a Q) (ρ a (V a.1 a.2.1 a.2.2)) x)
      (Measure.count.prod volume))
    (hC : ∀ k l i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop,
      CommutesWithIntegral (C k i Q) (Measure.count.prod volume)
        fun a : PartonState Flavor =>
          mellinTestFunction (convolve (D l i a Q) (ρ a (V a.1 a.2.1 a.2.2))) x) :
    FactorizesToAllOrders
      (fun n x Q => hadronicConvolution (fun a => A n a Q) (fun a => ρ a (V a.1 a.2.1 a.2.2)) x) C
      (fun l i x Q =>
        hadronicConvolution (fun a => D l i a Q) (fun a => ρ a (V a.1 a.2.1 a.2.2)) x) Λ p := by
  simp only [hadronicConvolution_def]
  exact (SoftHadronVertex.approximatesToAllOrders_integral hV hp hpN hpart hA fun n x hx =>
    eventually_integrable_orderConvolution (fun k l i => hC k l i x hx) n).congr'
    (fun _ _ _ => .rfl) fun n x hx =>
      eventually_orderConvolution_integral_right (fun k l i => hC k l i x hx) n

/-! ## The parton model -/

omit [MeasurableSpace Flavor] in
/-- **The parton model of an off-shell parton.** Let the hard scattering on a parton in the state
`a` be `h a Q δ(1 - z)`, where `h a Q` differs from the squared charge `e j ^ 2` of its flavour by
at most `r μ² / Q²` for `Q ≥ Q₀`, with `μ² = |k²| + kT²` the scale of the parton, and let the
parton have the momentum-fraction density `w a ξ ‖v ξ‖ ^ 2` for a bounded continuous function `v`
and a weight `w` that is bounded over the parton states at each `ξ ∈ (0, 1)`, such as one with a
factor `1 / ξ`. With the density `δᵢⱼ δ(1 - z)` of a parton in a parton, the observable factorises
with the Born coefficients `e i ^ 2 δ(1 - z)` and a remainder of power two in `μ / Q`, uniformly in
the parton state and in `v` up to the factor `‖v‖ ^ 2`. -/
theorem factorizesUniformly_born [DecidableEq Flavor] {𝓥 : Type*} [SeminormedAddCommGroup 𝓥]
    {e : Flavor → ℝ} {h : PartonState Flavor → ℝ → ℝ} {w : PartonState Flavor → ℝ → ℝ}
    {r Q₀ : ℝ} {B : ℝ → ℝ} (hw : ∀ a, ∀ ξ ∈ Ioo (0 : ℝ) 1, |w a ξ| ≤ B ξ)
    (hh : ∀ a, ∀ Q ≥ Q₀,
      |h a Q - e a.1 ^ 2| ≤ r * (offShellScale a.2.1 ‖a.2.2‖ / Q) ^ 2) :
    FactorizesUniformly (κ := PartonState Flavor × (ℝ →ᵇ 𝓥))
      (fun b n x Q => convolve (if n = 0 then deltaAtOne (h b.1 Q) else 0)
        (fun ξ => w b.1 ξ * ‖b.2 ξ‖ ^ 2) x)
      (fun k i _ => if k = 0 then deltaAtOne (e i ^ 2) else 0)
      (fun b l i y _ => convolve (if l = 0 ∧ i = b.1.1 then deltaAtOne 1 else 0)
        (fun ξ => w b.1 ξ * ‖b.2 ξ‖ ^ 2) y)
      (fun b => offShellScale b.1.2.1 ‖b.1.2.2‖) (fun b => ‖b.2‖ ^ 2) 2 := by
  refine factorizesUniformly_iff.mpr fun n x hx => ⟨|r| * B x, Q₀, 0, fun Q hQ b => ?_⟩
  have hB : 0 ≤ B x := (abs_nonneg _).trans (hw b.1 x hx)
  rw [orderConvolution_deltaAtOne _ _ _ _ _ hx.2.le]
  simp only [convolve_ite_deltaAtOne_one _ _ hx.2.le, pow_zero, mul_one, Real.rpow_two]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ite_true, true_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      convolve_deltaAtOne _ _ hx.2.le]
    rw [← sub_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖_‖)]
    calc |h b.1 Q - e b.1.1 ^ 2| * (|w b.1 x| * ‖b.2 x‖ ^ 2)
        ≤ (|r| * (offShellScale b.1.2.1 ‖b.1.2.2‖ / Q) ^ 2) * (B x * ‖b.2‖ ^ 2) := by
          gcongr
          · exact (hh b.1 Q hQ).trans (by gcongr; exact le_abs_self r)
          · exact hw b.1 x hx
          · exact BoundedContinuousFunction.norm_coe_le_norm _ x
      _ = _ := by ring
  · simp only [hn, ite_false, false_and, convolve_zero, mul_zero, Finset.sum_const_zero, sub_zero,
      abs_zero]
    positivity

/-- **The parton model of a hadron with off-shell partons.** Let the hard scattering on a parton in
the state `a` be `h a Q δ(1 - z)`, where, for `Q ≥ Q₀`, `h a Q` is jointly measurable in virtuality
and transverse momentum and differs from the squared charge `e j ^ 2` of its flavour by at most
`r μ² / Q²` for the scale `μ² = |k²| + kT²` of the parton. Let the hadron couple to its partons
through vertices of fall-off power at least two, valued in the bounded continuous functions of the
momentum fraction and jointly measurable in virtuality and transverse momentum. Let `w` be a weight
for the propagators and the phase space of the parton that, at each momentum fraction in `(0, 1)`,
is bounded over the parton states and jointly measurable in virtuality and transverse momentum.
Then the observable on the hadron is
`∑ j, e j ^ 2 * f j x` up to a remainder suppressed by two powers of `Λ / Q`, where the density
`f j x` is the integral of the weighted squared vertex over virtuality and transverse momentum. -/
theorem SoftHadronVertex.factorizesToAllOrders_born [MeasurableSingletonClass Flavor]
    {𝓥 : Type*} [SeminormedAddCommGroup 𝓥] {V : Flavor → ℝ → Space 2 → ℝ →ᵇ 𝓥}
    (hV : ∀ j, SoftHadronVertex (V j) Λ N) (hN : 2 ≤ N)
    (hVm : ∀ j, AEStronglyMeasurable (fun k : ℝ × Space 2 => V j k.1 k.2)) {e : Flavor → ℝ}
    {h : PartonState Flavor → ℝ → ℝ} {w : PartonState Flavor → ℝ → ℝ} {r Q₀ : ℝ}
    {B : ℝ → ℝ} (hw : ∀ a, ∀ ξ ∈ Ioo (0 : ℝ) 1, |w a ξ| ≤ B ξ)
    (hh : ∀ a, ∀ Q ≥ Q₀,
      |h a Q - e a.1 ^ 2| ≤ r * (offShellScale a.2.1 ‖a.2.2‖ / Q) ^ 2)
    (hwm : ∀ j, ∀ ξ ∈ Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun k : ℝ × Space 2 => w (j, k) ξ))
    (hhm : ∀ j, ∀ Q ≥ Q₀, AEStronglyMeasurable (fun k : ℝ × Space 2 => h (j, k) Q)) :
    FactorizesToAllOrders
      (fun n x Q => hadronicConvolution
        (fun a => if n = 0 then deltaAtOne (h a Q) else 0)
        (fun a ξ => w a ξ * ‖V a.1 a.2.1 a.2.2 ξ‖ ^ 2) x)
      (fun k i _ => if k = 0 then deltaAtOne (e i ^ 2) else 0)
      (fun l i x _ => if l = 0 then ∫ k : ℝ × Space 2, w (i, k) x * ‖V i k.1 k.2 x‖ ^ 2 else 0)
      Λ 2 := by
  classical
  have hpN : (2 : ℝ) < 4 * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  -- At fixed momentum fraction the vertex is again soft and measurable.
  have hVx (j : Flavor) (x : ℝ) := (hV j).eval_const x
  have hVxm (j : Flavor) (x : ℝ) : AEStronglyMeasurable (fun k : ℝ × Space 2 => V j k.1 k.2 x) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp_aestronglyMeasurable (hVm j)
  have hsq (j : Flavor) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      Integrable fun k : ℝ × Space 2 => w (j, k) x * ‖V j k.1 k.2 x‖ ^ 2 :=
    ((hVx j x).integrable_prod_sq hN (hVxm j x)).bdd_mul (hwm j x hx)
      (.of_forall fun k => hw _ x hx)
  refine (SoftHadronVertex.factorizesToAllOrders (V := V) (ρ := fun a v ξ => w a ξ * ‖v ξ‖ ^ 2)
    (A := fun n a Q => if n = 0 then deltaAtOne (h a Q) else 0)
    (D := fun l i a _ => if l = 0 ∧ i = a.1 then deltaAtOne 1 else 0)
    hV two_pos hpN (factorizesUniformly_born hw hh) ?_ ?_).congr
    (fun _ _ _ _ => rfl) fun n x hx Q => ?_
  · -- The integral defining the hadronic observable converges.
    refine fun n x hx => (eventually_ge_atTop Q₀).mono fun Q hQ =>
      integrable_count_prod_iff.mpr fun j => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ite_true, convolve_deltaAtOne _ _ hx.2.le]
      -- The correction to the squared charge is bounded by the second moment of the vertex.
      have hcorr : Integrable fun k : ℝ × Space 2 =>
          (h (j, k) Q - e j ^ 2) * (w (j, k) x * ‖V j k.1 k.2 x‖ ^ 2) := by
        refine (((hVx j x).integrable_offShellScale_sq_mul_sq hN (hVxm j x)).const_mul
          (r / Q ^ 2 * B x)).mono' (((hhm j Q hQ).sub aestronglyMeasurable_const).mul
            (hsq j hx).aestronglyMeasurable) (.of_forall fun k => ?_)
        rw [norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |h (j, k) Q - e j ^ 2| * (|w (j, k) x| * ‖V j k.1 k.2 x‖ ^ 2)
            ≤ (r * (offShellScale k.1 ‖k.2‖ / Q) ^ 2) * (B x * ‖V j k.1 k.2 x‖ ^ 2) :=
              mul_le_mul (hh (j, k) Q hQ)
                (mul_le_mul_of_nonneg_right (hw _ x hx) (sq_nonneg _)) (by positivity)
                ((abs_nonneg _).trans (hh (j, k) Q hQ))
          _ = _ := by ring
      refine (hcorr.add ((hsq j hx).const_mul (e j ^ 2))).congr (.of_forall fun k => ?_)
      simp only [Pi.add_apply]
      ring
    · simp [hn]
  · -- The Born coefficients commute with the integral defining the hadronic densities.
    refine fun k l i x hx => .of_forall fun Q => ?_
    split_ifs
    · refine commutesWithIntegral_deltaAtOne _ ?_
      simpa only [mellinTestFunction_one _ hx.2.le] using
        integrable_convolve_ite_deltaAtOne l hx.2.le (hsq i hx)
    · exact commutesWithIntegral_zero
  · -- The hadronic densities are the integrals of the weighted squared vertex.
    rw [orderConvolution_deltaAtOne _ _ _ _ _ hx.2.le,
      orderConvolution_deltaAtOne _ _ _ _ _ hx.2.le]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hadronicConvolution_ite_deltaAtOne
      (g := fun a ξ => w a ξ * ‖V a.1 a.2.1 a.2.2 ξ‖ ^ 2) n hx.2.le (hsq i hx)).symm

end EpsilonEridani.QFT.Factorization
