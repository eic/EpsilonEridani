/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.Defs
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Perturbation
import TauCeti.Topology.Order.Interval.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Limits of commuting uniformly continuous contraction semigroups

Let `G n` be pairwise commuting bounded operators on a real Banach space `X` whose exponentials
`exp (t G n)` are contractions for `t ≥ 0`. If `G n x` converges for every `x` in a dense set, then
`exp (t G n) x` converges for every `x`, uniformly for `t` in compact intervals, and the limits
form a strongly continuous contraction semigroup.

This constructs a semigroup whose generator is unbounded from a regularisation of the generator:
only the convergence of the regularised generators on a dense set is needed, and not a resolvent
estimate for the limit. The Yosida approximation of a dissipative operator is the regularisation
used in the Lumer-Phillips theorem; a generator given by a singular integral has the more direct
regularisation in which the singularity is cut off.

## Main definitions

* `TauCeti.Semigroups.commutingLimitSemigroup`: the limit contraction semigroup.

## Main results

* `TauCeti.Semigroups.tendsto_commutingLimitSemigroup`: its orbits are the limits of the orbits
  `exp (t G n) x`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Section II.3, where the argument is carried out for
  the Yosida approximants.
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped NNReal

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {G : ℕ → X →L[ℝ] X} {D : Set X}

/-- The orbits `t ↦ exp (t G n) x` of commuting contraction semigroups whose generators converge on
a dense set are uniformly Cauchy on `[0, T]`, for every `x`. -/
private theorem uniformCauchySeqOn_exp_smul_apply (hcomm : ∀ m n, Commute (G m) (G n))
    (hG : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) (T : ℝ) (x : X) :
    UniformCauchySeqOn (fun n (t : ℝ) => exp (t • G n) x) atTop (Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨x', hx', hxx'⟩ := Metric.dense_iff.1 hD x (ε / 3) (by positivity)
  obtain ⟨y, hy⟩ := hconv x' hxx'
  have hD' := uniformCauchySeqOn_exp_smul_apply_of_tendsto (𝕜 := ℝ) (S := Icc 0 T) (M := 1)
    (R := T) (Eventually.of_forall fun p => hcomm p.1 p.2) hy
    (Eventually.of_forall fun n t ht s hs => hG n _ (mul_nonneg hs.1 ht.1))
    (fun t ht => (abs_of_nonneg ht.1).trans_le ht.2)
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hD' (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  have hle (k : ℕ) : dist (exp (t • G k) x) (exp (t • G k) x') < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    refine ((exp (t • G k)).le_of_opNorm_le (hG k t ht.1) _).trans_lt ?_
    rwa [one_mul, ← dist_eq_norm, dist_comm]
  have h1 := dist_triangle4 (exp (t • G m) x) (exp (t • G m) x') (exp (t • G n) x')
    (exp (t • G n) x)
  have h2 := hN m hm n hn t ht
  have h3 := hle n
  rw [dist_comm] at h3
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h2
  linarith [hle m]

/-- The orbits `t ↦ exp (t G n) x` converge locally uniformly in `t ≥ 0`. -/
private theorem exists_tendstoUniformlyOn_exp_smul_apply
    (hcomm : ∀ m n, Commute (G m) (G n))
    (hG : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) (x : X) :
    ∃ u : ℝ → X, ∀ T, TendstoUniformlyOn (fun n (t : ℝ) => exp (t • G n) x) u atTop (Icc 0 T) := by
  have hc := uniformCauchySeqOn_exp_smul_apply hcomm hG hD hconv
  have hlim (t : ℝ) : ∃ y, 0 ≤ t → Tendsto (fun n => exp (t • G n) x) atTop (𝓝 y) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((hc t x).cauchySeq (right_mem_Icc.2 ht))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose u hu using hlim
  exact ⟨u, fun T => (hc T x).tendstoUniformlyOn_of_tendsto fun t ht => hu t ht.1⟩

/-- Commuting uniformly continuous contraction semigroups whose generators converge on a dense set
converge strongly to a contraction semigroup. -/
private theorem exists_contractionSemigroup_of_tendsto
    (hcomm : ∀ m n, Commute (G m) (G n))
    (hG : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) :
    ∃ S : ContractionSemigroup X, ∀ (t : ℝ≥0) (x : X),
      Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop (𝓝 (S t x)) := by
  choose u hu using exists_tendstoUniformlyOn_exp_smul_apply hcomm hG hD hconv
  have hlim (t : ℝ≥0) (x : X) : Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop (𝓝 (u x t)) :=
    (hu x t).tendsto_at (right_mem_Icc.2 t.coe_nonneg)
  have hbound (t : ℝ≥0) (n : ℕ) (x : X) : ‖exp ((t : ℝ) • G n) x‖ ≤ 1 * ‖x‖ :=
    (exp ((t : ℝ) • G n)).le_of_opNorm_le (hG n t t.coe_nonneg) x
  let S (t : ℝ≥0) : X →L[ℝ] X := LinearMap.mkContinuous
    { toFun := fun x => u x t
      map_add' := fun x y => tendsto_nhds_unique (hlim t (x + y)) <| by
        simpa only [map_add] using (hlim t x).add (hlim t y)
      map_smul' := fun c x => tendsto_nhds_unique (hlim t (c • x)) <| by
        simpa only [map_smul, RingHom.id_apply] using (hlim t x).const_smul c }
    1 fun x => le_of_tendsto (hlim t x).norm (Eventually.of_forall fun n => hbound t n x)
  have hS (t : ℝ≥0) (x : X) : S t x = u x t := rfl
  refine ⟨{ toFun := S, map_zero' := ?_, map_add' := fun s t => ?_, continuousAt_zero' := ?_,
            contracting := fun t => LinearMap.mkContinuous_norm_le _ zero_le_one _ }, hlim⟩
  · ext x
    refine tendsto_nhds_unique (hlim 0 x) ?_
    simp
  · ext x
    refine tendsto_nhds_unique (hlim (s + t) x) ?_
    have h := ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (Eventually.of_forall fun n => hG n s s.coe_nonneg) (hlim s (u x t)) (hlim t x)
    simpa only [NNReal.coe_add, ContinuousLinearMap.exp_add_smul_apply,
      ContinuousLinearMap.comp_apply, hS] using h
  · intro x
    have hcont : ContinuousOn (u x) (Ici 0) := TauCeti.continuousOn_Ici_of_forall_Icc fun T _ =>
      (hu x T).continuousOn (Frequently.of_forall fun n =>
        ((differentiable_exp_smul_const ℝ (G n)).continuous.clm_apply
          continuous_const).continuousOn)
    exact (hcont.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).continuousAt

/-- **The limit of commuting contraction semigroups.** For pairwise commuting bounded operators
`G n` whose exponentials `exp (t G n)`, `t ≥ 0`, are contractions, and which converge pointwise on
a dense set, the contraction semigroup `S t x = lim exp (t G n) x`
(`tendsto_commutingLimitSemigroup`). -/
def commutingLimitSemigroup (hcomm : ∀ m n, Commute (G m) (G n))
    (hG : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) : ContractionSemigroup X :=
  (exists_contractionSemigroup_of_tendsto hcomm hG hD hconv).choose

/-- The orbits of `commutingLimitSemigroup` are the limits of the orbits `exp (t G n) x`. -/
theorem tendsto_commutingLimitSemigroup (hcomm : ∀ m n, Commute (G m) (G n))
    (hG : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) (t : ℝ≥0) (x : X) :
    Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop
      (𝓝 (commutingLimitSemigroup hcomm hG hD hconv t x)) :=
  (exists_contractionSemigroup_of_tendsto hcomm hG hD hconv).choose_spec t x

end TauCeti.Semigroups
