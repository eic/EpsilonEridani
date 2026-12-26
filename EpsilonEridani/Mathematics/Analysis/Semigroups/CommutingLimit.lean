/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.Defs
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Complete
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Limits of commuting uniformly continuous contraction semigroups

Let `G n` be bounded operators on a real Banach space `X` which commute pairwise and whose
exponentials `exp (t G n)` are contractions for `t ≥ 0`, both from some index on, and which
converge pointwise on a dense set. Then `exp (t G n) x` converges for every `x`, uniformly for
`t` in compact intervals, and the limits form a strongly continuous contraction semigroup.

From a regularisation of the generator this can construct a semigroup whose generator is
unbounded: only the convergence of the regularised generators on a dense set is needed, and not a
resolvent estimate for the limit. The Yosida approximation of a dissipative operator is the
regularisation used in the Lumer-Phillips theorem; a generator given by a singular integral has
the more direct regularisation in which the singularity is cut off. The commutation and
contractivity hypotheses are eventual: finitely many of the `G n` may fail to commute or to have
contractive exponentials without affecting the limit.

## Main definitions

* `EpsilonEridani.commutingLimitSemigroup`: the limit contraction semigroup.

## Main results

* `EpsilonEridani.tendsto_commutingLimitSemigroup`: its orbits are the limits of the orbits
  `exp (t G n) x`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Section II.3, where the argument is carried out for
  the Yosida approximants.
* The central formal source of the construction is the compact-time Cauchy theorem
  `TauCeti.Semigroups.uniformCauchySeqOn_exp_smul_apply_of_tendsto`; the dense extension
  (`ContinuousLinearMap.uniformCauchySeqOn_apply_of_dense`), the common uniform limit
  (`TauCeti.exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn`) and the strong-limit
  packaging (`ContinuousLinearMap.exists_tendsto_apply_of_dense`) are TauCeti's.
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped NNReal

namespace EpsilonEridani

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {G : ℕ → X →L[ℝ] X} {D : Set X}

/-- The orbits `t ↦ exp (t G n) x` of eventually commuting contraction semigroups whose
generators converge on a dense set are uniformly Cauchy on `[0, T]`, for every `x`. -/
private theorem uniformCauchySeqOn_exp_smul_apply
    (hcomm : ∀ᶠ p in atTop ×ˢ atTop, Commute (G p.1) (G p.2))
    (hG : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) (T : ℝ) (x : X) :
    UniformCauchySeqOn (fun n (t : ℝ) => exp (t • G n) x) atTop (Icc 0 T) := by
  refine ContinuousLinearMap.uniformCauchySeqOn_apply_of_dense hD (C := 1)
    (f := fun n (t : ℝ) => exp (t • G n)) (s := Icc 0 T) ?_ ?_ x
  · filter_upwards [hG] with n hn t ht
    exact hn t ht.1
  · intro y hy
    obtain ⟨z, hz⟩ := hconv y hy
    exact TauCeti.Semigroups.uniformCauchySeqOn_exp_smul_apply_of_tendsto (𝕜 := ℝ)
      (S := Icc 0 T) (M := 1) (R := T) hcomm hz
      (hG.mono fun n hn t ht s hs => hn (s * t) (mul_nonneg hs.1 ht.1))
      (fun t ht => (abs_of_nonneg ht.1).trans_le ht.2)

/-- The orbits `t ↦ exp (t G n) x` converge locally uniformly in `t ≥ 0`. -/
private theorem exists_tendstoUniformlyOn_exp_smul_apply
    (hcomm : ∀ᶠ p in atTop ×ˢ atTop, Commute (G p.1) (G p.2))
    (hG : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) (x : X) :
    ∃ u : ℝ → X, ∀ T, TendstoUniformlyOn (fun n (t : ℝ) => exp (t • G n) x) u atTop (Icc 0 T) := by
  have hcauchy : ∀ s ∈ Set.range (fun T : ℝ => Icc (0 : ℝ) T),
      UniformCauchySeqOn (fun n (t : ℝ) => exp (t • G n) x) atTop s := by
    rintro s ⟨T, rfl⟩
    exact uniformCauchySeqOn_exp_smul_apply hcomm hG hD hconv T x
  obtain ⟨u, hu⟩ := TauCeti.exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn hcauchy
  exact ⟨u, fun T => hu (Icc 0 T) ⟨T, rfl⟩⟩

/-- Eventually commuting uniformly continuous contraction semigroups whose generators converge on
a dense set converge strongly to a contraction semigroup. -/
private theorem exists_contractionSemigroup_of_tendsto
    (hcomm : ∀ᶠ p in atTop ×ˢ atTop, Commute (G p.1) (G p.2))
    (hG : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup X, ∀ (t : ℝ≥0) (x : X),
      Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop (𝓝 (S t x)) := by
  choose u hu using exists_tendstoUniformlyOn_exp_smul_apply hcomm hG hD hconv
  have hlim (t : ℝ≥0) (x : X) : Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop (𝓝 (u x t)) :=
    (hu x t).tendsto_at (right_mem_Icc.2 t.coe_nonneg)
  have hop (t : ℝ≥0) : ∃ S : X →L[ℝ] X, ∀ x, Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop
      (𝓝 (S x)) :=
    ContinuousLinearMap.exists_tendsto_apply_of_dense hD (C := 1)
      (hG.mono fun n hn => hn t t.coe_nonneg) fun y _ => ⟨u y t, hlim t y⟩
  choose S hS using hop
  have heu : ∀ (t : ℝ≥0) (x : X), S t x = u x t := fun t x =>
    tendsto_nhds_unique (hS t x) (hlim t x)
  refine ⟨{ toFun := S, map_zero' := ?_, map_add' := fun s t => ?_, continuousAt_zero' := ?_,
            contracting := ?_ }, fun t x => hS t x⟩
  · ext x
    refine tendsto_nhds_unique (hS 0 x) ?_
    simp
  · ext x
    refine tendsto_nhds_unique (hS (s + t) x) ?_
    have h := ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (hG.mono fun n hn => hn s s.coe_nonneg) (hS s (S t x)) (hS t x)
    simpa only [NNReal.coe_add, ContinuousLinearMap.exp_add_smul_apply,
      ContinuousLinearMap.comp_apply] using h
  · intro x
    have hcont : ContinuousOn (u x) (Ici 0) := TauCeti.continuousOn_Ici_of_forall_Icc fun T _ =>
      (hu x T).continuousOn (Frequently.of_forall fun n =>
        ((differentiable_exp_smul_const ℝ (G n)).continuous.clm_apply
          continuous_const).continuousOn)
    simp only [heu]
    exact (hcont.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).continuousAt
  · intro t
    refine ContinuousLinearMap.opNorm_le_bound (S t) zero_le_one fun x => ?_
    refine le_of_tendsto (hS t x).norm ?_
    filter_upwards [hG] with n hn
    exact (exp ((t : ℝ) • G n)).le_of_opNorm_le (hn t t.coe_nonneg) x

/-- **The limit of eventually commuting contraction semigroups.** For bounded operators `G n` on a
Banach space which commute pairwise from some index on, whose exponentials `exp (t G n)`, `t ≥ 0`,
are contractions from some index on, and which converge pointwise on a dense set, the contraction
semigroup `S t x = lim exp (t G n) x` (`tendsto_commutingLimitSemigroup`). -/
def commutingLimitSemigroup (hcomm : ∀ᶠ p in atTop ×ˢ atTop, Commute (G p.1) (G p.2))
    (hG : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) :
    TauCeti.Semigroups.ContractionSemigroup X :=
  (exists_contractionSemigroup_of_tendsto hcomm hG hD hconv).choose

/-- The orbits of `commutingLimitSemigroup` are the limits of the orbits `exp (t G n) x`. -/
theorem tendsto_commutingLimitSemigroup (hcomm : ∀ᶠ p in atTop ×ˢ atTop, Commute (G p.1) (G p.2))
    (hG : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G n)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y)) (t : ℝ≥0) (x : X) :
    Tendsto (fun n => exp ((t : ℝ) • G n) x) atTop
      (𝓝 (commutingLimitSemigroup hcomm hG hD hconv t x)) :=
  (exists_contractionSemigroup_of_tendsto hcomm hG hD hconv).choose_spec t x

end EpsilonEridani
