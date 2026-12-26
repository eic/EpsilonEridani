/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import EpsilonEridani.Particles.OnShellPair
public import EpsilonEridani.Relativity.Poincare.CausalityExtensions
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.GeneralizedExtensions
public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Physlib.Relativity.Causality.TimeLike

/-!
# Target data and elastic kinematics for gravitational form factors

The gravitational form factors of a hadron are scalar functions of the momentum transfer of an
elastic transition `h(p) → h(p')` through the energy-momentum tensor. This module fixes the target
data, the kinematics of the transition, the frame in which spatial densities are defined, and the
dictionary between the variable `t ≤ 0` of the literature and the variable `Q² = -t ≥ 0` in which
the form factors are written.

* `Target` records the mass `M > 0` and the spin of the hadron (as `twiceSpin = 2 s`). The spin is
  carried by the target data so that spin-dependent statements can constrain it, by a hypothesis
  such as `T.twiceSpin = 0` for the pion or `T.twiceSpin = 1` for the nucleon.
* `ElasticKinematics T d` extends `EpsilonEridani.Particles.OnShellPair d T.mass`, a pair of
  on-shell momenta `p`, `p'` of the target `T` in `d + 1`-dimensional Minkowski space, by the
  condition that both have positive energy. From `OnShellPair` it inherits the average momentum
  `P = (p + p') / 2`, the transfer `Δ = p' - p`, `t = Δ²` and the identities `P · Δ = 0`,
  `P² = M² - t / 4`, `p · p' = M² - t / 2`, `p · Δ = -t / 2`, `p' · Δ = t / 2`, which hold for any
  two vectors on a common mass shell. It defines `Q2 = Q² = -t` as an element of `ℝ≥0`, and
  restates every one of these products in terms of `Q²`
  (`ElasticKinematics.minkowskiProduct_avgMomentum_self_eq_add_Q2` and its siblings). On
  `OnShellPair` only the squares `⟪Δ, Δ⟫ₘ = t`, `P² = M² - t / 4` and `P · Δ = 0` are `@[simp]`;
  the one-sided pairings are rewrite lemmas, in both the `t`- and the `Q²`-form. On elastic
  kinematics `t = -Q²` (`ElasticKinematics.tMom_eq_neg_Q2`) is `@[simp]` as well, so `simp`
  writes every invariant in `Q²`, the variable of the form factors, while `Q² = -t`
  (`ElasticKinematics.coe_Q2`) is a rewrite lemma. The constraint `t ≤ 0`
  (`ElasticKinematics.tMom_nonpos`) is proved from the mass shell and positive
  energy, by the reverse Cauchy–Schwarz inequality `M² ≤ p · p'`, and `t = 0` exactly in the forward
  direction `p = p'` (`ElasticKinematics.tMom_eq_zero_iff`). Every `Q² ≥ 0` is attained once there
  is a spatial dimension (`ElasticKinematics.Q2_surjective`). A non-zero vector orthogonal to `P` is
  space-like
  (`ElasticKinematics.minkowskiProduct_self_neg_of_minkowskiProduct_avgMomentum_eq_zero`), and
  with two spatial dimensions every transition has a *spectator*, a space-like vector orthogonal
  to both `P` and `Δ` (`ElasticKinematics.exists_spectator`); a forward transition has one with a
  single spatial dimension (`ElasticKinematics.exists_spectator_of_p_eq_pPrime`). Evaluating a
  tensor built from `P`, `Δ` and the metric on a spectator isolates its metric part.
* `ElasticKinematics.swap` exchanges the two momenta, and `ElasticKinematics.reflect` reflects both
  in the hyperplane orthogonal to a space-like vector. A reflection orthogonal to `P` and `Δ` fixes
  the transition (`ElasticKinematics.reflect_eq_self`) and the one in `Δ` exchanges its momenta
  (`ElasticKinematics.reflect_delta`). Two transitions have the same `Q²` exactly when a sequence of
  reflections carries one to the other (`ElasticKinematics.reflTransGen_reflect_iff_Q2_eq`).
* `ElasticKinematics.IsBreitFrame` is the frame in which `P` has no spatial part. In it
  `Δ⁰ = 0`, `p = (E, -Δ/2)`, `p' = (E, Δ/2)` with `E = √(M² + Q²/4)`, and `Q² = |Δ|²` is the
  square of the three-momentum transfer
  (`ElasticKinematics.IsBreitFrame.coe_Q2_eq_sq_norm_spatialPart_delta`). Every transition is
  carried by some restricted Lorentz transformation to a transition of the same target in its
  Breit frame (`ElasticKinematics.exists_mem_restricted_isBreitFrame`), and `t` is unchanged by it
  (`OnShellPair.tMom_eq_of_smul`).
* `ofLiteratureT` turns a function of `t ≤ 0`, as the literature writes form factors, into a
  function of `Q² ≥ 0`; on a transition its value at `Q²` is the original's value at `t`
  (`ofLiteratureT_Q2`). Its slope at the origin is minus the `t`-slope
  (`hasDerivWithinAt_ofLiteratureT_toNNReal_iff`, `derivWithin_ofLiteratureT_toNNReal`), and
  `∫_0^∞ dQ²` of it is `∫_{-∞}^0 dt` of the original (`setIntegral_ofLiteratureT_toNNReal`). A
  slope or a radius integral read off in the wrong variable changes sign, which is why every
  transcribed formula goes through this map.

The off-forward kinematics `EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics` extends the
same `OnShellPair` by a light-like direction and positive plus-momenta; the form factors depend on
neither, and here `t ≤ 0` comes from positive energy.

## References

* M. V. Polyakov and P. Schweitzer, *Forces inside hadrons: pressure, surface tension, mechanical
  radius, and all that*, Int. J. Mod. Phys. A **33** (2018) 1830025 (arXiv:1805.06596), §2.
* X. Ji, *Deeply virtual Compton scattering*, Phys. Rev. D **55** (1997) 7114
  (arXiv:hep-ph/9609381).
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Hadron
namespace GravitationalFormFactors

open Lorentz Lorentz.Vector Set MeasureTheory
open scoped InnerProductSpace NNReal

/-- A target hadron: its mass `M > 0` and its spin `s`, recorded as the natural number `2 s`
(`0` for a spin-zero target such as the pion, `1` for a spin-half target such as the nucleon). -/
@[ext]
structure Target where
  /-- The mass `M` of the target. -/
  mass : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- Twice the spin of the target. -/
  twiceSpin : ℕ

namespace Target

/-- The mass of a target is non-zero. -/
@[simp]
theorem mass_ne_zero (T : Target) : T.mass ≠ 0 := T.mass_pos.ne'

end Target

/-- Elastic kinematics `h(p) → h(p')` of a target `T` in `d + 1`-dimensional Minkowski space:
both momenta are on the mass shell of `T` (an `OnShellPair d T.mass`) and carry positive
energy. -/
@[ext]
structure ElasticKinematics (T : Target) (d : ℕ) extends Particles.OnShellPair d T.mass where
  /-- The incoming target has positive energy. -/
  timeComponent_p_pos : 0 < p.timeComponent
  /-- The outgoing target has positive energy. -/
  timeComponent_pPrime_pos : 0 < pPrime.timeComponent

namespace ElasticKinematics

open Particles.OnShellPair

variable {T : Target} {d : ℕ} (K : ElasticKinematics T d)

/-- The incoming momentum lies in the causal future of the origin. -/
lemma causallyFollows_zero_p : causallyFollows 0 K.p :=
  causallyFollows_zero_iff.mpr
    ⟨by rw [K.minkowskiProduct_p_self]; positivity, K.timeComponent_p_pos.le⟩

/-- The outgoing momentum lies in the causal future of the origin. -/
lemma causallyFollows_zero_pPrime : causallyFollows 0 K.pPrime :=
  causallyFollows_zero_iff.mpr
    ⟨by rw [K.minkowskiProduct_pPrime_self]; positivity, K.timeComponent_pPrime_pos.le⟩

/-- The reverse Cauchy–Schwarz inequality for the two target momenta, `M² ≤ p · p'`. -/
theorem sq_mass_le_minkowskiProduct_p_pPrime : T.mass ^ 2 ≤ ⟪K.p, K.pPrime⟫ₘ := by
  have h := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows K.causallyFollows_zero_p
    K.causallyFollows_zero_pPrime
  rwa [K.minkowskiProduct_p_self, K.minkowskiProduct_pPrime_self,
    Real.sqrt_sq T.mass_pos.le, ← sq] at h

/-- The invariant momentum transfer of an elastic transition is non-positive, `t ≤ 0`. -/
theorem tMom_nonpos : K.tMom ≤ 0 := by
  linarith [K.sq_mass_le_minkowskiProduct_p_pPrime, K.minkowskiProduct_p_pPrime_eq]

/-- The momentum transfer vanishes exactly in the forward direction: `t = 0 ↔ p = p'`. -/
theorem tMom_eq_zero_iff : K.tMom = 0 ↔ K.p = K.pPrime := by
  refine ⟨fun ht => ?_, fun h => by simp [tMom_def, delta_def, h]⟩
  have hM := T.mass_pos
  have heq : ⟪K.p, K.pPrime⟫ₘ = √⟪K.p, K.p⟫ₘ * √⟪K.pPrime, K.pPrime⟫ₘ := by
    rw [K.minkowskiProduct_p_pPrime_eq, ht, K.minkowskiProduct_p_self,
      K.minkowskiProduct_pPrime_self, Real.sqrt_sq hM.le]
    ring
  -- equality in reverse Cauchy–Schwarz makes the momenta proportional, and the common mass
  -- shell fixes the factor to one
  have hp : ⟪K.p, K.p⟫ₘ ≠ 0 := by rw [K.minkowskiProduct_p_self]; positivity
  have hp' : ⟪K.pPrime, K.pPrime⟫ₘ ≠ 0 := by rw [K.minkowskiProduct_pPrime_self]; positivity
  have hpp := K.minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self
  obtain ⟨μ, hμ, h | h⟩ := (minkowskiProduct_eq_iff_of_causallyFollows K.causallyFollows_zero_p
    K.causallyFollows_zero_pPrime).mp heq
  · exact (eq_of_nonneg_of_minkowskiProduct_self_eq_of_eq_smul hμ hp hpp.symm h).symm
  · exact eq_of_nonneg_of_minkowskiProduct_self_eq_of_eq_smul hμ hp' hpp h

/-- The non-negative momentum-transfer variable `Q² = -t ≥ 0`, in which the gravitational form
factors are written. -/
def Q2 : ℝ≥0 := ⟨-K.tMom, neg_nonneg.mpr K.tMom_nonpos⟩

/-- The dictionary `Q² = -t`. This is deliberately not a `simp` lemma: `Q²` is the variable in
which statements about form factors are written, so `simp` should not rewrite it into `t`. -/
lemma coe_Q2 : (K.Q2 : ℝ) = -K.tMom := (rfl)

/-- The dictionary `t = -Q²`. It is a `simp` lemma, so that on elastic kinematics `simp` writes
every invariant in the variable `Q²` of the form factors. -/
@[simp]
lemma tMom_eq_neg_Q2 : K.tMom = -(K.Q2 : ℝ) := by
  rw [coe_Q2, neg_neg]

/-- `Q² = 0` exactly in the forward direction `p = p'`. It is a `@[simp]` lemma, so that `simp`
recognizes a vanishing transfer in the variable `Q²`: together with `tMom_eq_neg_Q2` it reduces
`t = 0` to `Q² = 0` and then to `p = p'`. -/
@[simp]
lemma Q2_eq_zero_iff : K.Q2 = 0 ↔ K.p = K.pPrime := by
  rw [← NNReal.coe_eq_zero, coe_Q2, neg_eq_zero, tMom_eq_zero_iff]

/-- The invariant mass squared of the average momentum in terms of `Q²`, `P² = M² + Q² / 4`.

It is a `@[simp]` lemma at higher priority than the inherited
`OnShellPair.minkowskiProduct_avgMomentum_self_eq`, which rewrites the same left-hand side to
`M² - t / 4`: on elastic kinematics `simp` writes the square of the average momentum in this
form, the variable `Q²` of the form factors. -/
@[simp 1100]
lemma minkowskiProduct_avgMomentum_self_eq_add_Q2 :
    ⟪K.avgMomentum, K.avgMomentum⟫ₘ = T.mass ^ 2 + K.Q2 / 4 := by
  rw [minkowskiProduct_avgMomentum_self_eq, coe_Q2]
  ring

/-- The product of the two target momenta in terms of `Q²`, `p · p' = M² + Q² / 2`. -/
lemma minkowskiProduct_p_pPrime_eq_add_Q2 : ⟪K.p, K.pPrime⟫ₘ = T.mass ^ 2 + K.Q2 / 2 := by
  rw [minkowskiProduct_p_pPrime_eq, tMom_eq_neg_Q2]
  ring

/-- The incoming momentum paired with the transfer in terms of `Q²`, `p · Δ = Q² / 2`. -/
lemma minkowskiProduct_p_delta_eq_Q2_div_two : ⟪K.p, K.delta⟫ₘ = K.Q2 / 2 := by
  rw [minkowskiProduct_p_delta_eq, tMom_eq_neg_Q2, neg_neg]

/-- The outgoing momentum paired with the transfer in terms of `Q²`, `p' · Δ = -Q² / 2`. -/
lemma minkowskiProduct_pPrime_delta_eq_neg_Q2_div_two :
    ⟪K.pPrime, K.delta⟫ₘ = -(K.Q2 : ℝ) / 2 := by
  rw [minkowskiProduct_pPrime_delta_eq, tMom_eq_neg_Q2]

/-- The average momentum paired with the incoming momentum in terms of `Q²`,
`P · p = M² + Q² / 4`. -/
lemma minkowskiProduct_avgMomentum_p_eq_add_Q2 :
    ⟪K.avgMomentum, K.p⟫ₘ = T.mass ^ 2 + K.Q2 / 4 := by
  rw [minkowskiProduct_avgMomentum_p_eq, tMom_eq_neg_Q2]
  ring

/-- The average momentum paired with the outgoing momentum in terms of `Q²`,
`P · p' = M² + Q² / 4`. -/
lemma minkowskiProduct_avgMomentum_pPrime_eq_add_Q2 :
    ⟪K.avgMomentum, K.pPrime⟫ₘ = T.mass ^ 2 + K.Q2 / 4 := by
  rw [minkowskiProduct_avgMomentum_pPrime_eq, tMom_eq_neg_Q2]
  ring

/-- The average momentum is time-like, `0 < P²`. -/
lemma minkowskiProduct_avgMomentum_self_pos : 0 < ⟪K.avgMomentum, K.avgMomentum⟫ₘ := by
  rw [minkowskiProduct_avgMomentum_self_eq_add_Q2]
  positivity [T.mass_pos]

/-- The average momentum has positive energy. -/
lemma timeComponent_avgMomentum_pos : 0 < K.avgMomentum.timeComponent := by
  have h1 := K.timeComponent_p_pos
  have h2 := K.timeComponent_pPrime_pos
  simp only [avgMomentum_def, apply_smul, apply_add]
  positivity

/-! ### Attained momentum transfers -/

/-- Every target has an elastic transition, for instance the forward one at rest,
`p = p' = (M, 0)`. -/
instance : Nonempty (ElasticKinematics T d) :=
  ⟨{ p := ofTimeAndSpatial T.mass 0
     pPrime := ofTimeAndSpatial T.mass 0
     minkowskiProduct_p_self := by simp [sq]
     minkowskiProduct_pPrime_self := by simp [sq]
     timeComponent_p_pos := by simpa using T.mass_pos
     timeComponent_pPrime_pos := by simpa using T.mass_pos }⟩

/-- With at least one spatial dimension every `Q² ≥ 0` is the momentum transfer of an elastic
transition of `T`: the transition with energies `√(M² + Q² / 4)` and opposite three-momenta of
length `√Q² / 2`. -/
theorem Q2_surjective (hd : 1 ≤ d) : Function.Surjective (Q2 : ElasticKinematics T d → ℝ≥0) := by
  intro q
  set E := √(T.mass ^ 2 + q / 4)
  set s : EuclideanSpace ℝ (Fin d) := (√(q : ℝ) / 2) • EuclideanSpace.single ⟨0, hd⟩ 1
  have hs : ⟪s, s⟫_ℝ = q / 4 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt q.coe_nonneg]
    norm_num
  have hE : E * E = T.mass ^ 2 + q / 4 := Real.mul_self_sqrt (by positivity)
  have hE0 : 0 < E := Real.sqrt_pos.mpr (by positivity [T.mass_pos])
  -- the Minkowski product of two vectors of energy `E` is `M² + Q² / 4` minus the spatial product
  have hmink (a b : EuclideanSpace ℝ (Fin d)) :
      ⟪ofTimeAndSpatial E a, ofTimeAndSpatial E b⟫ₘ = T.mass ^ 2 + q / 4 - ⟪a, b⟫_ℝ := by
    rw [minkowskiProduct_ofTimeAndSpatial_eq, hE]
  refine ⟨{ p := ofTimeAndSpatial E (-s)
            pPrime := ofTimeAndSpatial E s
            minkowskiProduct_p_self := ?_
            minkowskiProduct_pPrime_self := ?_
            timeComponent_p_pos := by simpa using hE0
            timeComponent_pPrime_pos := by simpa using hE0 }, ?_⟩
  · rw [hmink, inner_neg_left, inner_neg_right, neg_neg, hs]
    ring
  · rw [hmink, hs]
    ring
  · refine NNReal.eq ?_
    rw [coe_Q2, tMom_def, delta_def, minkowskiProduct_sub_self]
    simp only [hmink, inner_neg_left, inner_neg_right, neg_neg, hs]
    ring

/-! ### Spectators -/

/-- A non-zero vector Minkowski-orthogonal to the average momentum is space-like, since the
average momentum is time-like. -/
lemma minkowskiProduct_self_neg_of_minkowskiProduct_avgMomentum_eq_zero {e : Vector d}
    (he : e ≠ 0) (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) : ⟪e, e⟫ₘ < 0 :=
  minkowskiProduct_self_neg_of_timeLike_orthogonal
    ((timeLike_iff_norm_sq_pos _).mpr K.minkowskiProduct_avgMomentum_self_pos) he hPe

/-- With at least two spatial dimensions every elastic transition has a spectator: a space-like
vector Minkowski-orthogonal to the average momentum `P` and to the transfer `Δ`. -/
theorem exists_spectator (hd : 2 ≤ d) :
    ∃ e : Vector d, ⟪K.avgMomentum, e⟫ₘ = 0 ∧ ⟪K.delta, e⟫ₘ = 0 ∧ ⟪e, e⟫ₘ < 0 := by
  obtain ⟨e, he, h⟩ :=
    exists_ne_zero_forall_minkowskiProduct_eq_zero (by rw [Fintype.card_fin]; omega)
      ![K.avgMomentum, K.delta]
  have hP : ⟪K.avgMomentum, e⟫ₘ = 0 := by simpa using h 0
  exact ⟨e, hP, by simpa using h 1,
    K.minkowskiProduct_self_neg_of_minkowskiProduct_avgMomentum_eq_zero he hP⟩

/-- A forward transition `p = p'` has a spectator as soon as there is one spatial dimension: the
transfer vanishes, so a space-like vector orthogonal to `P = p` suffices. -/
theorem exists_spectator_of_p_eq_pPrime (hd : 1 ≤ d) (h : K.p = K.pPrime) :
    ∃ e : Vector d, ⟪K.avgMomentum, e⟫ₘ = 0 ∧ ⟪K.delta, e⟫ₘ = 0 ∧ ⟪e, e⟫ₘ < 0 := by
  obtain ⟨e, he, h'⟩ :=
    exists_ne_zero_forall_minkowskiProduct_eq_zero (by rw [Fintype.card_fin]; omega)
      ![K.avgMomentum]
  have hP : ⟪K.avgMomentum, e⟫ₘ = 0 := by simpa using h' 0
  exact ⟨e, hP, by simp [K.delta_eq_zero_iff.mpr h],
    K.minkowskiProduct_self_neg_of_minkowskiProduct_avgMomentum_eq_zero he hP⟩

/-! ### Lorentz invariance of the momentum transfer -/

/-- Two elastic transitions related by a Lorentz transformation have the same `Q²`. -/
lemma Q2_eq_of_smul {K' : ElasticKinematics T d} {Λ : LorentzGroup d}
    (hp : K'.p = Λ • K.p) (hp' : K'.pPrime = Λ • K.pPrime) : K'.Q2 = K.Q2 :=
  NNReal.eq <| by rw [coe_Q2, coe_Q2, K.tMom_eq_of_smul (K' := K'.toOnShellPair) hp hp']

/-! ### Exchange of the momenta -/

/-- Exchange the incoming and outgoing momenta. -/
def swap : ElasticKinematics T d where
  toOnShellPair := K.toOnShellPair.swap
  timeComponent_p_pos := by simpa using K.timeComponent_pPrime_pos
  timeComponent_pPrime_pos := by simpa using K.timeComponent_p_pos

@[simp] lemma toOnShellPair_swap : K.swap.toOnShellPair = K.toOnShellPair.swap := (rfl)

@[simp] lemma swap_swap : K.swap.swap = K := by ext <;> simp

@[simp]
lemma Q2_swap : K.swap.Q2 = K.Q2 :=
  NNReal.eq <| by rw [coe_Q2, coe_Q2, toOnShellPair_swap, OnShellPair.tMom_swap]

/-! ### Reflections -/

section Reflection

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := d))

/-- The reflection in the hyperplane orthogonal to a space-like vector preserves the forward mass
shell. -/
private lemma timeComponent_reflection_pos {e p : Vector d} (he : ⟪e, e⟫ₘ < 0)
    (hp : 0 < ⟪p, p⟫ₘ) (hp0 : 0 < p.timeComponent) :
    0 < (LinearMap.BilinForm.reflection η e p).timeComponent := by
  have hR := LinearMap.BilinForm.isOrthogonal_reflection η isSymm_toBilinForm_minkowskiProduct e p p
  simp only [ContinuousLinearMap.toBilinForm_apply] at hR
  -- `p · R p = p² - 2 (e·p)² / e² > 0`, so `p` and `R p` lie in the same light cone
  have hpR : 0 < ⟪p, LinearMap.BilinForm.reflection η e p⟫ₘ := by
    rw [LinearMap.BilinForm.reflection_apply, map_sub, map_smul, minkowskiProduct_symm p e]
    simp only [ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    have h : 2 * ⟪e, e⟫ₘ⁻¹ * ⟪e, p⟫ₘ * ⟪e, p⟫ₘ ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos two_pos.le (inv_nonpos.mpr he.le)) (mul_self_nonneg _)
    linarith
  rcases (minkowskiProduct_pos_iff_of_timeLike ((timeLike_iff_norm_sq_pos _).mpr hp)
    ((timeLike_iff_norm_sq_pos _).mpr (hR.symm ▸ hp))).mp hpR with h | h
  · exact h.2
  · exact absurd h.1 hp0.not_gt

/-- The reflection of an elastic transition in the hyperplane orthogonal to a space-like vector
`e`: both momenta are reflected. -/
def reflect (e : Vector d) (he : ⟪e, e⟫ₘ < 0) : ElasticKinematics T d where
  p := LinearMap.BilinForm.reflection η e K.p
  pPrime := LinearMap.BilinForm.reflection η e K.pPrime
  minkowskiProduct_p_self :=
    (LinearMap.BilinForm.isOrthogonal_reflection η isSymm_toBilinForm_minkowskiProduct e _ _).trans
      K.minkowskiProduct_p_self
  minkowskiProduct_pPrime_self :=
    (LinearMap.BilinForm.isOrthogonal_reflection η isSymm_toBilinForm_minkowskiProduct e _ _).trans
      K.minkowskiProduct_pPrime_self
  timeComponent_p_pos := timeComponent_reflection_pos he
    (by rw [K.minkowskiProduct_p_self]; positivity [T.mass_pos]) K.timeComponent_p_pos
  timeComponent_pPrime_pos := timeComponent_reflection_pos he
    (by rw [K.minkowskiProduct_pPrime_self]; positivity [T.mass_pos]) K.timeComponent_pPrime_pos

variable {e : Vector d} (he : ⟪e, e⟫ₘ < 0)

@[simp]
lemma p_reflect : (K.reflect e he).p = LinearMap.BilinForm.reflection η e K.p := (rfl)

@[simp]
lemma pPrime_reflect :
    (K.reflect e he).pPrime = LinearMap.BilinForm.reflection η e K.pPrime := (rfl)

@[simp]
lemma avgMomentum_reflect :
    (K.reflect e he).avgMomentum = LinearMap.BilinForm.reflection η e K.avgMomentum := by
  simp only [avgMomentum_def, p_reflect, pPrime_reflect, map_smul, map_add]

@[simp]
lemma delta_reflect :
    (K.reflect e he).delta = LinearMap.BilinForm.reflection η e K.delta := by
  simp only [delta_def, p_reflect, pPrime_reflect, map_sub]

/-- A reflection preserves the momentum transfer. -/
@[simp]
lemma Q2_reflect : (K.reflect e he).Q2 = K.Q2 :=
  NNReal.eq <| by
    rw [coe_Q2, coe_Q2, tMom_def, tMom_def, delta_reflect]
    exact congrArg Neg.neg
      (LinearMap.BilinForm.isOrthogonal_reflection η isSymm_toBilinForm_minkowskiProduct e _ _)

/-- A reflection orthogonal to the average momentum and to the transfer fixes the transition. -/
lemma reflect_eq_self (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0) :
    K.reflect e he = K := by
  have hp := K.minkowskiProduct_p_eq_zero_of_spectator hPe hΔe
  have hp' := K.minkowskiProduct_pPrime_eq_zero_of_spectator hPe hΔe
  rw [minkowskiProduct_symm] at hp hp'
  exact ElasticKinematics.ext (LinearMap.BilinForm.reflection_apply_of_orthogonal η e _ hp)
    (LinearMap.BilinForm.reflection_apply_of_orthogonal η e _ hp')

/-- Off the forward direction the reflection in the transfer `Δ` exchanges the two momenta. -/
lemma reflect_delta (hΔ : ⟪K.delta, K.delta⟫ₘ < 0) : K.reflect K.delta hΔ = K.swap := by
  have h := K.minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self.symm
  refine ElasticKinematics.ext ?_ ?_
  · rw [p_reflect, delta_def, toOnShellPair_swap, p_swap]
    exact LinearMap.BilinForm.reflection_sub_apply_right η isSymm_toBilinForm_minkowskiProduct h
      (by rw [ContinuousLinearMap.toBilinForm_apply, ← delta_def]; exact hΔ.ne)
  · rw [pPrime_reflect, delta_def, toOnShellPair_swap, pPrime_swap]
    exact LinearMap.BilinForm.reflection_sub_apply_left η isSymm_toBilinForm_minkowskiProduct h
      (by rw [ContinuousLinearMap.toBilinForm_apply, ← delta_def]; exact hΔ.ne)

/-- Two momenta on the forward mass shell are exchanged by a reflection in a space-like vector,
their difference, unless they are equal. -/
private lemma minkowskiProduct_sub_self_neg {p q : Vector d} (hp : ⟪p, p⟫ₘ = T.mass ^ 2)
    (hq : ⟪q, q⟫ₘ = T.mass ^ 2) (hp0 : 0 < p.timeComponent) (hq0 : 0 < q.timeComponent)
    (hpq : p ≠ q) : ⟪p - q, p - q⟫ₘ < 0 := by
  let K₀ : ElasticKinematics T d := ⟨⟨q, p, hq, hp⟩, hq0, hp0⟩
  have ht : K₀.tMom = ⟪p - q, p - q⟫ₘ := by rw [tMom_def, delta_def]
  exact ht ▸ lt_of_le_of_ne K₀.tMom_nonpos fun h => hpq (K₀.tMom_eq_zero_iff.mp h).symm

/-- **Transitivity on the transitions of given `Q²`.** Two elastic transitions of a target have the
same `Q²` exactly when they are related by a sequence of reflections in space-like vectors. -/
theorem reflTransGen_reflect_iff_Q2_eq {K K' : ElasticKinematics T d} :
    Relation.ReflTransGen (fun K₁ K₂ : ElasticKinematics T d => ∃ e he, K₂ = K₁.reflect e he) K K' ↔
      K.Q2 = K'.Q2 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, he, rfl⟩ := h
      rw [ih, Q2_reflect]
  intro hQ
  have hη := isSymm_toBilinForm_minkowskiProduct (d := d)
  -- a first reflection matches the incoming momenta
  obtain ⟨K₁, h₁, hp, hQ₁⟩ : ∃ K₁ : ElasticKinematics T d,
      Relation.ReflTransGen (fun K₁ K₂ : ElasticKinematics T d => ∃ e he, K₂ = K₁.reflect e he)
        K K₁ ∧ K₁.p = K'.p ∧ K₁.Q2 = K'.Q2 := by
    by_cases hp : K.p = K'.p
    · exact ⟨K, .refl, hp, hQ⟩
    have he := minkowskiProduct_sub_self_neg K.minkowskiProduct_p_self K'.minkowskiProduct_p_self
      K.timeComponent_p_pos K'.timeComponent_p_pos hp
    exact ⟨K.reflect _ he, .single ⟨_, he, rfl⟩,
      LinearMap.BilinForm.reflection_sub_apply_left η hη
        (K.minkowskiProduct_p_self.trans K'.minkowskiProduct_p_self.symm) he.ne, by
        rw [Q2_reflect, hQ]⟩
  refine h₁.trans ?_
  by_cases hp' : K₁.pPrime = K'.pPrime
  · rw [ElasticKinematics.ext hp hp']
  -- a second one, orthogonal to the incoming momentum, matches the outgoing momenta
  have he := minkowskiProduct_sub_self_neg K₁.minkowskiProduct_pPrime_self
    K'.minkowskiProduct_pPrime_self K₁.timeComponent_pPrime_pos K'.timeComponent_pPrime_pos hp'
  have horth : ⟪K₁.pPrime - K'.pPrime, K₁.p⟫ₘ = 0 := by
    have h1 := K₁.minkowskiProduct_p_pPrime_eq_add_Q2
    have h2 := K'.minkowskiProduct_p_pPrime_eq_add_Q2
    rw [minkowskiProduct_symm, map_sub, h1, hp, h2, hQ₁, sub_self]
  refine .single ⟨_, he, ElasticKinematics.ext ?_ ?_⟩
  · exact (hp.symm.trans (LinearMap.BilinForm.reflection_apply_of_orthogonal η _ _ horth).symm)
  · exact (LinearMap.BilinForm.reflection_sub_apply_left η hη
      (K₁.minkowskiProduct_pPrime_self.trans K'.minkowskiProduct_pPrime_self.symm) he.ne).symm

end Reflection

/-! ### The Breit frame -/

/-- The Breit frame of an elastic transition: the average momentum `P` has no spatial part, so
that `p = (E, -Δ/2)` and `p' = (E, Δ/2)`. Spatial densities of the energy-momentum tensor are
Fourier transforms in this frame. -/
def IsBreitFrame : Prop := K.avgMomentum.spatialPart = 0

/-- The defining property of the Breit frame, `P = (P⁰, 0)`. -/
lemma isBreitFrame_iff : K.IsBreitFrame ↔ K.avgMomentum.spatialPart = 0 := Iff.rfl

/-- The Breit frame is the frame in which the two target three-momenta are opposite. -/
lemma isBreitFrame_iff_spatialPart_pPrime_eq_neg :
    K.IsBreitFrame ↔ K.pPrime.spatialPart = -K.p.spatialPart := by
  rw [isBreitFrame_iff, spatialPart_avgMomentum_eq, smul_eq_zero, eq_neg_iff_add_eq_zero,
    add_comm K.p.spatialPart K.pPrime.spatialPart]
  exact or_iff_right (inv_ne_zero two_ne_zero)

namespace IsBreitFrame

variable {K}

/-- In the Breit frame the average momentum has no spatial part. -/
lemma spatialPart_avgMomentum_eq_zero (h : K.IsBreitFrame) : K.avgMomentum.spatialPart = 0 :=
  K.isBreitFrame_iff.mp h

/-- In the Breit frame the energy transfer vanishes, `Δ⁰ = 0`. -/
lemma timeComponent_delta_eq_zero (h : K.IsBreitFrame) : K.delta.timeComponent = 0 := by
  have hPΔ := K.minkowskiProduct_avgMomentum_delta_eq_zero
  rw [minkowskiProduct_eq_timeComponent_spatialPart, h.spatialPart_avgMomentum_eq_zero,
    inner_zero_left, sub_zero] at hPΔ
  exact (mul_eq_zero.mp hPΔ).resolve_left K.timeComponent_avgMomentum_pos.ne'

/-- In the Breit frame `Q²` is the square of the three-momentum transfer, `Q² = |Δ|²`. -/
lemma coe_Q2_eq_sq_norm_spatialPart_delta (h : K.IsBreitFrame) :
    (K.Q2 : ℝ) = ‖K.delta.spatialPart‖ ^ 2 := by
  rw [coe_Q2, tMom_def, minkowskiProduct_self_eq_sq_sub, h.timeComponent_delta_eq_zero]
  ring

/-- In the Breit frame the energy of the average momentum is `P⁰ = √(M² + Q² / 4)`. -/
lemma timeComponent_avgMomentum_eq (h : K.IsBreitFrame) :
    K.avgMomentum.timeComponent = √(T.mass ^ 2 + K.Q2 / 4) := by
  have hP := K.minkowskiProduct_avgMomentum_self_eq_add_Q2
  rw [minkowskiProduct_self_eq_sq_sub, h.spatialPart_avgMomentum_eq_zero, norm_zero] at hP
  rw [← hP, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq K.timeComponent_avgMomentum_pos.le]

/-- In the Breit frame the incoming energy is `p⁰ = √(M² + Q² / 4)`. -/
lemma timeComponent_p_eq (h : K.IsBreitFrame) :
    K.p.timeComponent = √(T.mass ^ 2 + K.Q2 / 4) := by
  rw [K.p_eq_avgMomentum_sub]
  simp only [apply_sub, apply_smul, h.timeComponent_delta_eq_zero, mul_zero, sub_zero,
    h.timeComponent_avgMomentum_eq]

/-- In the Breit frame the outgoing energy is `p'⁰ = √(M² + Q² / 4)`. -/
lemma timeComponent_pPrime_eq (h : K.IsBreitFrame) :
    K.pPrime.timeComponent = √(T.mass ^ 2 + K.Q2 / 4) := by
  rw [K.pPrime_eq_avgMomentum_add]
  simp only [apply_add, apply_smul, h.timeComponent_delta_eq_zero, mul_zero, add_zero,
    h.timeComponent_avgMomentum_eq]

/-- In the Breit frame the incoming three-momentum is `-Δ / 2`. -/
lemma spatialPart_p_eq (h : K.IsBreitFrame) :
    K.p.spatialPart = -((2⁻¹ : ℝ) • K.delta.spatialPart) := by
  rw [K.p_eq_avgMomentum_sub, spatialPart_sub, spatialPart_smul,
    h.spatialPart_avgMomentum_eq_zero, zero_sub]

/-- In the Breit frame the outgoing three-momentum is `Δ / 2`. -/
lemma spatialPart_pPrime_eq (h : K.IsBreitFrame) :
    K.pPrime.spatialPart = (2⁻¹ : ℝ) • K.delta.spatialPart := by
  rw [K.pPrime_eq_avgMomentum_add, spatialPart_add, spatialPart_smul,
    h.spatialPart_avgMomentum_eq_zero, zero_add]

end IsBreitFrame

/-- Every elastic transition is carried by some restricted Lorentz transformation `Λ` to an elastic
transition of the same target, with momenta `Λ p`, `Λ p'`, in its Breit frame. By
`OnShellPair.tMom_eq_of_smul` the transformed transition has the same `t`. -/
theorem exists_mem_restricted_isBreitFrame :
    ∃ Λ ∈ LorentzGroup.restricted d, ∃ K' : ElasticKinematics T d,
      K'.p = Λ • K.p ∧ K'.pPrime = Λ • K.pPrime ∧ K'.IsBreitFrame := by
  -- the witness is the generalised boost taking the velocity `P / √(P²)` of the average momentum
  -- to rest
  obtain ⟨Λ, hΛ, hΛP⟩ := LorentzGroup.exists_mem_restricted_spatialPart_smul_eq_zero
    K.minkowskiProduct_avgMomentum_self_pos K.timeComponent_avgMomentum_pos
  -- `Λ` is orthochronous, so it keeps an on-shell momentum of positive energy at positive energy
  have hposp : 0 < (Λ • K.p).timeComponent :=
    timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos
      hΛ.2 K.causallyFollows_zero_p (by rw [K.minkowskiProduct_p_self]; positivity [T.mass_pos])
  have hposp' : 0 < (Λ • K.pPrime).timeComponent :=
    timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos
      hΛ.2 K.causallyFollows_zero_pPrime
      (by rw [K.minkowskiProduct_pPrime_self]; positivity [T.mass_pos])
  let K' : ElasticKinematics T d :=
    { p := Λ • K.p
      pPrime := Λ • K.pPrime
      minkowskiProduct_p_self := by rw [minkowskiProduct_invariant, K.minkowskiProduct_p_self]
      minkowskiProduct_pPrime_self := by
        rw [minkowskiProduct_invariant, K.minkowskiProduct_pPrime_self]
      timeComponent_p_pos := hposp
      timeComponent_pPrime_pos := hposp' }
  have hav : K'.avgMomentum = Λ • K.avgMomentum :=
    K.avgMomentum_eq_of_smul (K' := K'.toOnShellPair) (Λ := Λ) rfl rfl
  exact ⟨Λ, hΛ, K', rfl, rfl, by rw [isBreitFrame_iff, hav, hΛP]⟩

end ElasticKinematics

/-! ### The literature dictionary `t ↦ Q² = -t` -/

/-- The dictionary from the literature's variable `t ≤ 0` to `Q² = -t ≥ 0`: a function `f` of `t`
becomes the function `Q² ↦ f (-Q²)` on `ℝ≥0`. Only the values of `f` on `t ≤ 0` enter
(`ofLiteratureT_eq_ofLiteratureT_iff`). -/
def ofLiteratureT (f : ℝ → ℝ) : ℝ≥0 → ℝ := fun q => f (-(q : ℝ))

/-- The translated function evaluated at `Q²` is the original evaluated at `-Q²`. -/
lemma ofLiteratureT_apply (f : ℝ → ℝ) (q : ℝ≥0) : ofLiteratureT f q = f (-(q : ℝ)) := (rfl)

/-- On an elastic transition, the translated function evaluated at `Q²` is the original evaluated
at `t`. It is a rewrite lemma, not a `simp` lemma: `simp` keeps elastic kinematics in the variable
`Q²` (`ElasticKinematics.tMom_eq_neg_Q2`), and this lemma goes the other way. -/
lemma ofLiteratureT_Q2 {T : Target} {d : ℕ} (f : ℝ → ℝ) (K : ElasticKinematics T d) :
    ofLiteratureT f K.Q2 = f K.tMom := by
  rw [ofLiteratureT_apply, ElasticKinematics.coe_Q2, neg_neg]

/-- On `Q² ≥ 0` read as a real number, the translated function is `Q² ↦ f (-Q²)`. -/
lemma ofLiteratureT_toNNReal (f : ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ofLiteratureT f q.toNNReal = f (-q) := by
  rw [ofLiteratureT_apply, Real.coe_toNNReal q hq]

/-- On `Q² ≥ 0` read as a real number, the translated function agrees with `Q² ↦ f (-Q²)`. -/
lemma eqOn_ofLiteratureT_toNNReal (f : ℝ → ℝ) :
    EqOn (fun q : ℝ => ofLiteratureT f q.toNNReal) (fun q => f (-q)) (Ici 0) :=
  fun _ hq => ofLiteratureT_toNNReal f hq

/-- Two functions of `t` give the same function of `Q²` exactly when they agree on `t ≤ 0`. -/
lemma ofLiteratureT_eq_ofLiteratureT_iff {f g : ℝ → ℝ} :
    ofLiteratureT f = ofLiteratureT g ↔ EqOn f g (Iic 0) := by
  refine ⟨fun h t ht => ?_, fun h => funext fun q => h (neg_nonpos.mpr q.val_nonneg)⟩
  have h' := congrFun h (-t).toNNReal
  rwa [ofLiteratureT_toNNReal f (neg_nonneg.mpr ht), ofLiteratureT_toNNReal g (neg_nonneg.mpr ht),
    neg_neg] at h'

open scoped Pointwise in
/-- The slope in `Q²` at the origin is minus the slope in `t`: `ofLiteratureT f`, read on `Q² ≥ 0`,
has right derivative `f'` at `0` exactly when `f` has left derivative `-f'` at `0`. -/
theorem hasDerivWithinAt_ofLiteratureT_toNNReal_iff {f : ℝ → ℝ} {f' : ℝ} :
    HasDerivWithinAt (fun q : ℝ => ofLiteratureT f q.toNNReal) f' (Ici 0) 0 ↔
      HasDerivWithinAt f (-f') (Iic 0) 0 := by
  rw [(Filter.eventuallyEq_of_mem self_mem_nhdsWithin (eqOn_ofLiteratureT_toNNReal f)
    ).hasDerivWithinAt_iff_of_mem (by simp)]
  -- `x ↦ f (-x)` is `f` composed with multiplication by `-1`
  simpa [neg_one_mul, MulAction.one_smul] using
    hasDerivWithinAt_comp_mul_left_smul_iff (c := (-1 : ℝ)) (f := f) (f' := -f') (s := Ici 0)
      (x := 0)

/-- The slope in `Q²` at the origin is minus the slope in `t` at the origin. -/
theorem derivWithin_ofLiteratureT_toNNReal (f : ℝ → ℝ) :
    derivWithin (fun q : ℝ => ofLiteratureT f q.toNNReal) (Ici 0) 0 =
      -derivWithin f (Iic 0) 0 := by
  rw [derivWithin_congr (eqOn_ofLiteratureT_toNNReal f)
    (eqOn_ofLiteratureT_toNNReal f self_mem_Ici), derivWithin_comp_neg, neg_zero, Set.neg_Ici,
    neg_zero]

/-- `∫_0^∞ dQ²` of the translated function is `∫_{-∞}^0 dt` of the original. -/
theorem setIntegral_ofLiteratureT_toNNReal (f : ℝ → ℝ) :
    ∫ q in Ioi (0 : ℝ), ofLiteratureT f q.toNNReal = ∫ t in Iic (0 : ℝ), f t := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun q (hq : q ∈ Ioi 0) => ofLiteratureT_toNNReal f (le_of_lt hq)), integral_comp_neg_Ioi,
    neg_zero]

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani
