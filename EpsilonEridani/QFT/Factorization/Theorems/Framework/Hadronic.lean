/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.CommutesWithIntegral
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Collinear
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Partonic
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.SoftHadronVertex
import EpsilonEridani.Mathematics.MeasureTheory.Integral.ProdExtensions
import Mathlib.Topology.ContinuousMap.Bounded.Normed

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

The vertex must fall off fast enough for the weight to have a moment of order `p` in the parton
scale. With the vertex bounded by the cutoff to the power `N` (`SoftHadronVertex`) it is enough that
`p < 4 (N - 1)`. For the remainder power `p = 2` of inclusive deep-inelastic scattering this holds
for every `N ≥ 2`, and `N = 2` is also the least power for which the square of the cutoff is
integrable over virtuality and transverse momentum
(`integrable_prod_hadronVertexCutoff_pow_sq_iff`).

## Main definitions

* `FactorizesUniformly F C f μ w p`: each member `a` of a family of targets factorises to all
  orders with the coefficient functionals `C` and its own densities `f a`, with a remainder
  suppressed by the power `p` of `μ a / Q`, where the constants are the same for every target up
  to the weight `w a`.
* `PartonState Flavor`: flavour, virtuality and transverse momentum of the struck parton.
* `hadronicConvolution A g x`: the sum over flavours and the integral over virtuality and transverse
  momentum of `A a ⊗ g a` at `x`, with `g a` the momentum-fraction density of the parton state
  `a` in the hadron.

## Main results

* `FactorizesUniformly.integral`: the integral over a uniformly factorising family of targets
  factorises, with the integrated densities.
* `SoftHadronVertex.factorizesToAllOrders`: **hadronic factorisation from partonic
  factorisation**, for a hadron vertex cut off at the scale `Λ`.
* `FactorizesUniformly.of_partonicOrderConvolution`: partonic observables that are the partonic
  Cauchy sums of `C` with parton-in-parton densities factorise uniformly, without remainder.
* `SoftHadronVertex.factorizesToAllOrders_born`: the parton model with a correction of relative
  order `μ² / Q²` to the hard scattering, for which every hypothesis is verified.

## Implementation notes

The partonic statement is required for every value `v : E` of the vertex, paired with the
density `ρ v` of the momentum fraction that it produces, with a remainder bounded by `‖v‖ ^ 2`. The
norm of `E` therefore records the regularity in the momentum fraction that the remainder needs.
For vertices valued in the bounded continuous functions of the momentum fraction, with
`ρ v ξ = ‖v ξ‖ ^ 2`, it is the supremum norm, which suffices when the remainder is a measure in the
momentum fraction. A remainder containing plus distributions needs a norm that controls a
Lipschitz constant as well.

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

variable {κ κ' Flavor : Type*} [Fintype Flavor]

/-! ## Uniform factorisation of a family of targets -/

/-- A family of targets, indexed by `a : κ`, *factorises uniformly*: at each order `n` and momentum
fraction `x ∈ (0, 1)`, the observable `F a n x Q` is the collinear sum of the common coefficient
functionals `C` with the densities `f a` of the target, up to a remainder bounded by
`c (μ a / Q) ^ p (1 + |log (Q / μ a)|) ^ m * w a` for `Q ≥ Q₀`, with `c`, `Q₀` and `m` the same for
all targets. Here `μ a` is the scale of the target and `w a` its weight. -/
def FactorizesUniformly (F : κ → ℕ → ℝ → ℝ → ℝ) (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : κ → ℕ → Flavor → ℝ → ℝ → ℝ) (μ w : κ → ℝ) (p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ∀ a,
    |F a n x Q - orderConvolution C (f a) n x Q| ≤
      c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a

variable {F : κ → ℕ → ℝ → ℝ → ℝ} {C : ℕ → Flavor → ℝ → CoefficientFunctional}
  {f : κ → ℕ → Flavor → ℝ → ℝ → ℝ} {μ w : κ → ℝ} {p Λ : ℝ}

/-- Defining property of `FactorizesUniformly`. -/
theorem factorizesUniformly_iff :
    FactorizesUniformly F C f μ w p ↔
      ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ∀ a,
        |F a n x Q - orderConvolution C (f a) n x Q| ≤
          c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a :=
  Iff.rfl

namespace FactorizesUniformly

/-- A family of targets that factorise without remainder factorises uniformly. -/
theorem of_eq (h : ∀ a n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ Q, F a n x Q = orderConvolution C (f a) n x Q) :
    FactorizesUniformly F C f μ w p :=
  factorizesUniformly_iff.mpr fun n x hx => ⟨0, 0, 0, fun Q _ a => by simp [h a n x hx Q]⟩

/-- Each member of a uniformly factorising family factorises to all orders, at its own scale. -/
theorem factorizesToAllOrders (h : FactorizesUniformly F C f μ w p) (a : κ) :
    FactorizesToAllOrders (F a) C (f a) (μ a) p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := factorizesUniformly_iff.mp h n x hx
  exact powerSuppressed_def.mpr ⟨c * w a, Q₀, m, fun Q hQ => (hb Q hQ a).trans_eq (by ring)⟩

/-- A family of targets can be reindexed. -/
theorem comp (h : FactorizesUniformly F C f μ w p) (e : κ' → κ) :
    FactorizesUniformly (fun a => F (e a)) C (fun a => f (e a)) (μ ∘ e) (w ∘ e) p :=
  factorizesUniformly_iff.mpr fun n x hx =>
    let ⟨c, Q₀, m, hb⟩ := factorizesUniformly_iff.mp h n x hx
    ⟨c, Q₀, m, fun Q hQ a => hb Q hQ (e a)⟩

/-- For nonnegative target scales, the weight can be replaced by a larger one, up to a constant. -/
theorem mono_weight (h : FactorizesUniformly F C f μ w p) (hμ : ∀ a, 0 ≤ μ a) {w' : κ → ℝ} {K : ℝ}
    (hw : ∀ a, |w a| ≤ K * w' a) : FactorizesUniformly F C f μ w' p := by
  refine factorizesUniformly_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := factorizesUniformly_iff.mp h n x hx
  refine ⟨|c| * K, max Q₀ 0, m, fun Q hQ a => (hb Q (le_of_max_le_left hQ) a).trans ?_⟩
  have hG : 0 ≤ (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hμ a) (le_of_max_le_right hQ)) p) (by positivity)
  calc c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a
      = c * w a * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) := by ring
    _ ≤ |c| * (K * w' a) * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hG
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw a) (abs_nonneg c)
    _ = |c| * K * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w' a := by ring

/-- The remainder bound at the target scale `μ` splits into the gauge at the scale `Λ` and a moment
of `μ / Λ`. -/
private theorem gauge_le {μ Λ Q : ℝ} (hμ : 0 ≤ μ) (hΛ : 0 < Λ) (hQ : 0 < Q) (p : ℝ) (m : ℕ) :
    (μ / Q) ^ p * (1 + |Real.log (Q / μ)|) ^ m ≤
      (Λ / Q) ^ p * (1 + |Real.log (Q / Λ)|) ^ m *
        ((μ / Λ) ^ p * (1 + |Real.log (μ / Λ)|) ^ m) := by
  have hpow : (μ / Q) ^ p = (Λ / Q) ^ p * (μ / Λ) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity), mul_comm, div_mul_div_cancel₀ hΛ.ne']
  have hlog : 1 + |Real.log (Q / μ)| ≤
      (1 + |Real.log (Q / Λ)|) * (1 + |Real.log (μ / Λ)|) := by
    have h : |Real.log (Q / μ)| ≤ |Real.log (Q / Λ)| + |Real.log (μ / Λ)| := by
      rcases hμ.eq_or_lt with rfl | hμ
      · simp
      · rw [show Real.log (Q / μ) = Real.log (Q / Λ) - Real.log (μ / Λ) by
          rw [← Real.log_div (by positivity) (by positivity), div_div_div_cancel_right₀ hΛ.ne']]
        exact abs_sub _ _
    nlinarith [mul_nonneg (abs_nonneg (Real.log (Q / Λ))) (abs_nonneg (Real.log (μ / Λ)))]
  calc (μ / Q) ^ p * (1 + |Real.log (Q / μ)|) ^ m
      ≤ (μ / Q) ^ p * ((1 + |Real.log (Q / Λ)|) * (1 + |Real.log (μ / Λ)|)) ^ m := by
        gcongr
    _ = _ := by rw [hpow, mul_pow]; ring

/-- **Factorisation of an integral over targets.** Let a family of targets factorise uniformly with
coefficient functionals `C`, densities `f a` and nonnegative scales `μ a`. If the moments
`∫ (μ a / Λ) ^ p (1 + |log (μ a / Λ)|) ^ m w a dν(a)` of the weight converge, and the coefficient
functionals commute with the integral of the densities, then the integrated observable factorises
with the same coefficient functionals and the integrated densities, with a remainder suppressed
by the same power of `Λ / Q`. -/
theorem integral [MeasurableSpace κ] {ν : Measure κ} (h : FactorizesUniformly F C f μ w p)
    (hμ : ∀ a, 0 ≤ μ a) (hΛ : 0 < Λ)
    (hmom : ∀ m : ℕ, Integrable
      (fun a => (μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m * w a) ν)
    (hF : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop, Integrable (fun a => F a n x Q) ν)
    (hC : ∀ k l i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop, CommutesWithIntegral (C k i Q) ν
      fun a => mellinTestFunction (fun y => f a l i y Q) x) :
    FactorizesToAllOrders (fun n x Q => ∫ a, F a n x Q ∂ν) C
      (fun l i x Q => ∫ a, f a l i x Q ∂ν) Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := factorizesUniformly_iff.mp h n x hx
  set I : ℝ := ∫ a, |(μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m * w a| ∂ν
  have hC' : ∀ᶠ Q in atTop, ∀ kl ∈ antidiagonal n, ∀ i, CommutesWithIntegral (C kl.1 i Q) ν
      fun a => mellinTestFunction (fun y => f a kl.2 i y Q) x :=
    (Filter.eventually_all_finset _).mpr fun kl _ =>
      Filter.eventually_all.mpr fun i => hC kl.1 kl.2 i x hx
  refine (powerSuppressed_rpow_mul_one_add_abs_log_pow hΛ.le p m).of_isBigO
    (Asymptotics.IsBigO.of_bound (|c| * I) ?_)
  filter_upwards [hF n x hx, hC', eventually_ge_atTop Q₀, eventually_gt_atTop 0]
    with Q hFQ hCQ hQ hQ0
  -- The collinear sum of the integrated densities is the integral of the collinear sums.
  have hint : ∀ kl ∈ antidiagonal n, Integrable
      (fun a => ∑ i, convolve (C kl.1 i Q) (fun y => f a kl.2 i y Q) x) ν := fun kl hkl =>
    integrable_finsetSum _ fun i _ => (hCQ kl hkl i).integrable_convolve
  have hsum : orderConvolution C (fun l i x Q => ∫ a, f a l i x Q ∂ν) n x Q =
      ∫ a, orderConvolution C (f a) n x Q ∂ν := by
    simp only [orderConvolution_def]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [integral_finsetSum _ fun i _ => (hCQ kl hkl i).integrable_convolve]
    exact Finset.sum_congr rfl fun i _ => (hCQ kl hkl i).convolve_integral
  have hOC : Integrable (fun a => orderConvolution C (f a) n x Q) ν := by
    simpa only [orderConvolution_def] using integrable_finsetSum _ hint
  have hgauge : 0 ≤ (Λ / Q) ^ p * (1 + |Real.log (Q / Λ)|) ^ m := by positivity
  rw [hsum, ← integral_sub hFQ hOC, Real.norm_of_nonneg hgauge]
  calc ‖∫ a, F a n x Q - orderConvolution C (f a) n x Q ∂ν‖
      ≤ ∫ a, |c| * ((Λ / Q) ^ p * (1 + |Real.log (Q / Λ)|) ^ m) *
          |(μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m * w a| ∂ν := by
        refine norm_integral_le_of_norm_le ((hmom m).abs.const_mul _) (.of_forall fun a => ?_)
        have hM : 0 ≤ (μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m :=
          mul_nonneg (Real.rpow_nonneg (div_nonneg (hμ a) hΛ.le) p) (by positivity)
        have hG : 0 ≤ (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m :=
          mul_nonneg (Real.rpow_nonneg (div_nonneg (hμ a) hQ0.le) p) (by positivity)
        rw [Real.norm_eq_abs, abs_mul _ (w a), abs_of_nonneg hM]
        calc |F a n x Q - orderConvolution C (f a) n x Q|
            ≤ |c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a| :=
              (hb Q hQ a).trans (le_abs_self _)
          _ = |c| * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) * |w a| := by
              rw [mul_assoc c, abs_mul, abs_mul, abs_of_nonneg hG]
          _ ≤ |c| * ((Λ / Q) ^ p * (1 + |Real.log (Q / Λ)|) ^ m *
                ((μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m)) * |w a| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (gauge_le (hμ a) hΛ hQ0 p m) (abs_nonneg c)) (abs_nonneg _)
          _ = _ := by ring
    _ = |c| * I * ((Λ / Q) ^ p * (1 + |Real.log (Q / Λ)|) ^ m) := by
        rw [integral_const_mul]
        ring

end FactorizesUniformly

/-! ## Partonic factorisation with densities of a parton in a parton -/

/-- The convolution of the partonic Cauchy sum with a density `g` of the parton `j` is the collinear
sum with the densities `D l i j ⊗ g`: the density of `i` in `j`, folded with the density of `j`. The
hypotheses are those of `CoefficientFunctional.convolve_conv`. -/
theorem convolve_partonicOrderConvolution {D : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional}
    {Q : ℝ} (hC : ∀ k i, DependsOn (C k i Q) (Ioi 0)) (hD : ∀ l i j, DependsOn (D l i j Q) (Iic 1))
    (hDsmul : ∀ l i j, ∀ c : ℝ, 0 < c → ∀ φ, D l i j Q (c • φ) = c * D l i j Q φ)
    (g : ℝ → ℝ) (n : ℕ) (j : Flavor) (x : ℝ) :
    convolve (partonicOrderConvolution (fun k i => C k i Q) (fun l i j => D l i j Q) n j) g x =
      orderConvolution C (fun l i y Q => convolve (D l i j Q) g y) n x Q := by
  simp only [partonicOrderConvolution_def, orderConvolution_def, convolve_sum,
    convolve_conv (hC _ _) (hD _ _ _) (hDsmul _ _ _)]

/-- **Exact partonic factorisation is uniform.** Let the observable on the parton `j a` in the state
`a` be the partonic Cauchy sum of `C` with parton-in-parton densities `D a`, and let `g a` be the
momentum-fraction density of that parton. Then the observables folded with `g a` factorise
uniformly, for every scale, weight and power. -/
theorem FactorizesUniformly.of_partonicOrderConvolution
    {D : κ → ℕ → Flavor → Flavor → ℝ → CoefficientFunctional}
    (hC : ∀ k i Q, DependsOn (C k i Q) (Ioi 0))
    (hD : ∀ a l i j Q, DependsOn (D a l i j Q) (Iic 1))
    (hDsmul : ∀ a l i j Q, ∀ c : ℝ, 0 < c → ∀ φ, D a l i j Q (c • φ) = c * D a l i j Q φ)
    (j : κ → Flavor) (g : κ → ℝ → ℝ) (μ w : κ → ℝ) (p : ℝ) :
    FactorizesUniformly
      (fun a n x Q => convolve
        (partonicOrderConvolution (fun k i => C k i Q) (fun l i j => D a l i j Q) n (j a)) (g a) x)
      C (fun a l i y Q => convolve (D a l i (j a) Q) (g a) y) μ w p :=
  .of_eq fun a n x _ Q => convolve_partonicOrderConvolution (fun k i => hC k i Q)
    (fun l i j => hD a l i j Q) (fun l i j => hDsmul a l i j Q) (g a) n (j a) x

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

variable {E : Type*} [SeminormedAddCommGroup E] {V : Flavor → ℝ → Space 2 → E} {N : ℕ}

/-- **Hadronic factorisation from partonic factorisation.** Let the hadron couple to its partons
through vertices `V j` cut off at the hadronic scale `Λ` with fall-off power `N`, and let `ρ v` be
the momentum-fraction density produced by the value `v` of the vertex. Suppose that the observable
`A n a Q` on a parton in the state `a` factorises with coefficient functionals `C` and
parton-in-parton densities `D l i a Q`, with a remainder of power `p` in the ratio of the scale
`√(|k²| + kT²)` of the parton to `Q`, uniformly in the state and in the vertex value `v` up to the
factor `‖v‖ ^ 2`. If `0 < p < 4 (N - 1)`, then the hadronic observable factorises with the same
coefficient functionals, with the hadronic densities `D l i ⊗ ρ (V)` integrated over the parton
states, and with a remainder suppressed by the power `p` of `Λ / Q`.

The hypotheses `hA` and `hC` say that the integral defining the hadronic observable converges and
that the coefficient functionals commute with the integral defining the hadronic densities. -/
theorem SoftHadronVertex.factorizesToAllOrders (hV : ∀ j, SoftHadronVertex (V j) Λ N)
    (hp : 0 < p) (hpN : p < 4 * ((N : ℝ) - 1)) {ρ : E → ℝ → ℝ}
    {A : ℕ → PartonState Flavor → ℝ → CoefficientFunctional}
    {D : ℕ → Flavor → PartonState Flavor → ℝ → CoefficientFunctional}
    (hpart : FactorizesUniformly (κ := PartonState Flavor × E)
      (fun b n x Q => convolve (A n b.1 Q) (ρ b.2) x) C
      (fun b l i y Q => convolve (D l i b.1 Q) (ρ b.2) y)
      (fun b => offShellScale b.1.2.1 ‖b.1.2.2‖) (fun b => ‖b.2‖ ^ 2) p)
    (hA : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop, Integrable
      (fun a : PartonState Flavor => convolve (A n a Q) (ρ (V a.1 a.2.1 a.2.2)) x)
      (Measure.count.prod volume))
    (hC : ∀ k l i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop,
      CommutesWithIntegral (C k i Q) (Measure.count.prod volume)
        fun a : PartonState Flavor =>
          mellinTestFunction (convolve (D l i a Q) (ρ (V a.1 a.2.1 a.2.2))) x) :
    FactorizesToAllOrders
      (fun n x Q => hadronicConvolution (fun a => A n a Q) (fun a => ρ (V a.1 a.2.1 a.2.2)) x) C
      (fun l i x Q =>
        hadronicConvolution (fun a => D l i a Q) (fun a => ρ (V a.1 a.2.1 a.2.2)) x) Λ p := by
  cases isEmpty_or_nonempty Flavor
  · -- Without flavours both sides vanish.
    exact ApproximatesToAllOrders.of_eq fun n x _ Q => by
      simp [hadronicConvolution_def, orderConvolution_def, Measure.eq_zero_of_isEmpty]
  have hΛ : 0 < Λ := (hV (Classical.arbitrary Flavor)).scale_pos
  choose _ c hc hb using fun j => softHadronVertex_iff.mp (hV j)
  have hweight (a : PartonState Flavor) : |‖V a.1 a.2.1 a.2.2‖ ^ 2| ≤
      (∑ j, c j ^ 2) * (hadronVertexCutoff Λ a.2.1 ‖a.2.2‖ ^ N) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb a.1 a.2.1 a.2.2) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ a.1))
      (sq_nonneg _)
  simp only [hadronicConvolution_def]
  exact ((hpart.comp fun a : PartonState Flavor => (a, V a.1 a.2.1 a.2.2)).mono_weight
    (fun a => offShellScale_nonneg _ _) hweight).integral (fun a => offShellScale_nonneg _ _) hΛ
    (fun m => (integrable_offShellScale_rpow_mul_log_pow_mul_cutoff hΛ hp hpN m).comp_snd _) hA hC

/-! ## The parton model -/

/-- **The parton model of a hadron with off-shell partons.** Let the hard scattering on a parton of
flavour `j` be `δ(1 - z)` times the squared charge `e j ^ 2` with a correction `r j μ² / Q²` for the
scale `μ² = |k²| + kT²` of the parton. For vertices of fall-off power at least two, valued in the
bounded continuous functions of the momentum fraction, the observable on the hadron is
`∑ j, e j ^ 2 * f j x` up to a remainder suppressed by two powers of `Λ / Q`, where the density
`f j x` is the integral of the squared vertex over virtuality and transverse momentum. -/
theorem SoftHadronVertex.factorizesToAllOrders_born [MeasurableSingletonClass Flavor]
    {𝓥 : Type*} [SeminormedAddCommGroup 𝓥] {V : Flavor → ℝ → Space 2 → ℝ →ᵇ 𝓥}
    (hV : ∀ j, SoftHadronVertex (V j) Λ N) (hN : 2 ≤ N)
    (hVm : ∀ j, AEStronglyMeasurable (fun k : ℝ × Space 2 => V j k.1 k.2)) (e r : Flavor → ℝ) :
    FactorizesToAllOrders
      (fun n x Q => hadronicConvolution
        (fun a => if n = 0 then
          deltaAtOne (e a.1 ^ 2 + r a.1 * (offShellScale a.2.1 ‖a.2.2‖ / Q) ^ 2) else 0)
        (fun a ξ => ‖V a.1 a.2.1 a.2.2 ξ‖ ^ 2) x)
      (fun k i _ => if k = 0 then deltaAtOne (e i ^ 2) else 0)
      (fun l i x _ => if l = 0 then ∫ k : ℝ × Space 2, ‖V i k.1 k.2 x‖ ^ 2 else 0) Λ 2 := by
  classical
  have hpN : (2 : ℝ) < 4 * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  -- The squared vertex at fixed momentum fraction, and its second moment, are integrable.
  have hle (j : Flavor) (x : ℝ) (k : ℝ × Space 2) : ‖V j k.1 k.2 x‖ ^ 2 ≤ ‖V j k.1 k.2‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm _ x) 2
  have hm (j : Flavor) (x : ℝ) :
      AEStronglyMeasurable (fun k : ℝ × Space 2 => ‖V j k.1 k.2 x‖ ^ 2) :=
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp_aestronglyMeasurable
      (hVm j)).norm.pow 2
  have hsq (j : Flavor) (x : ℝ) : Integrable (fun k : ℝ × Space 2 => ‖V j k.1 k.2 x‖ ^ 2) :=
    ((hV j).integrable_prod_sq hN (hVm j)).mono' (hm j x) (.of_forall fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle j x k)
  have hmom (j : Flavor) (x : ℝ) : Integrable
      (fun k : ℝ × Space 2 => offShellScale k.1 ‖k.2‖ ^ 2 * ‖V j k.1 k.2 x‖ ^ 2) := by
    have hΛ := (hV j).scale_pos
    refine (((hV j).integrable_offShellScale_rpow_mul_log_pow_mul_sq two_pos hpN 0
      (hVm j)).const_mul (Λ ^ 2)).mono' (.mul ?_ (hm j x)) (.of_forall fun k => ?_)
    · simp only [offShellScale_sq]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity), pow_zero, mul_one, Real.rpow_two, div_pow,
        ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hΛ.ne')]
      exact mul_le_mul_of_nonneg_left (hle j x k) (sq_nonneg _)
  -- The density of a parton in a parton is `δᵢⱼ δ(1 - z)` at order zero and vanishes beyond.
  let D : ℕ → Flavor → PartonState Flavor → ℝ → CoefficientFunctional :=
    fun l i a _ => if l = 0 ∧ i = a.1 then deltaAtOne 1 else 0
  have hD (l : ℕ) (i : Flavor) (a : PartonState Flavor) (Q : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
      convolve (D l i a Q) g x = if l = 0 ∧ i = a.1 then g x else 0 := by
    simp only [D]
    split_ifs <;> simp [hx]
  have hDint (l : ℕ) (i : Flavor) (Q : ℝ) {x : ℝ} (hx : x ≤ 1) : Integrable
      (fun a : PartonState Flavor =>
        convolve (D l i a Q) (fun ξ => ‖V a.1 a.2.1 a.2.2 ξ‖ ^ 2) x)
      (Measure.count.prod volume) := by
    refine integrable_count_prod_iff.mpr fun j => ?_
    simp only [hD _ _ _ _ _ hx]
    split_ifs
    exacts [hsq j x, integrable_zero _ _ _]
  refine (SoftHadronVertex.factorizesToAllOrders (V := V) (ρ := fun v ξ => ‖v ξ‖ ^ 2)
    (C := fun k i _ => if k = 0 then deltaAtOne (e i ^ 2) else 0)
    (A := fun n a Q => if n = 0 then
      deltaAtOne (e a.1 ^ 2 + r a.1 * (offShellScale a.2.1 ‖a.2.2‖ / Q) ^ 2) else 0) (D := D)
    hV two_pos hpN ?_ ?_ ?_).congr (fun _ _ _ _ => rfl) fun n x hx Q => ?_
  · -- The remainder of the partonic statement is the correction to the squared charge.
    refine factorizesUniformly_iff.mpr fun n x hx => ⟨∑ j, |r j|, 0, 0, fun Q _ b => ?_⟩
    rw [orderConvolution_deltaAtOne _ _ _ _ _ hx.2.le]
    simp only [hD _ _ _ _ _ hx.2.le, pow_zero, mul_one, Real.rpow_two]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ite_true, true_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        convolve_deltaAtOne _ _ hx.2.le]
      rw [add_mul, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (_ / Q)),
        abs_of_nonneg (sq_nonneg ‖_‖)]
      gcongr
      · exact Finset.single_le_sum (f := fun j => |r j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ _)
      · exact BoundedContinuousFunction.norm_coe_le_norm _ x
    · simp only [hn, ite_false, false_and, convolve_zero, mul_zero, Finset.sum_const_zero, sub_zero,
        abs_zero]
      positivity
  · refine fun n x hx => .of_forall fun Q => integrable_count_prod_iff.mpr fun j => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ite_true, convolve_deltaAtOne _ _ hx.2.le]
      refine (((hsq j x).const_mul (e j ^ 2)).add ((hmom j x).const_mul (r j / Q ^ 2))).congr
        (.of_forall fun k => ?_)
      simp only [Pi.add_apply]
      ring
    · simp [hn]
  · refine fun k l i x hx => .of_forall fun Q => ?_
    split_ifs
    · refine commutesWithIntegral_deltaAtOne _ ?_
      simpa only [mellinTestFunction_one _ hx.2.le] using hDint l i Q hx.2.le
    · exact commutesWithIntegral_zero
  · refine orderConvolution_congr_of_eqOn _ (fun l _ i y hy => ?_) hx.1
    simp only [hadronicConvolution_def]
    rw [integral_count_prod (integrable_count_prod_iff.mp (hDint l i Q hy.2))]
    simp only [hD _ _ _ _ _ hy.2]
    rcases eq_or_ne l 0 with rfl | hl
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
      simp
    · simp [hl]

end EpsilonEridani.QFT.Factorization
