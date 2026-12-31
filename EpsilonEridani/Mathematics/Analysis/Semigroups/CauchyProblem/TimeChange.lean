/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Semigroups.Generator.Basic
import EpsilonEridani.Mathematics.Analysis.Semigroups.Generator.OrbitDerivativeExtensions
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Calculus.Deriv.OperatorFamily
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# The Cauchy problem with a time-dependent rate

Let `A` be the generator of a strongly continuous semigroup `S`. The equation
`u' t = b t • A (u t)`, in which a scalar rate `b` multiplies a fixed generator, is solved by a
change of time: if `θ` is a primitive of `b`, its solutions are `u t = S (θ t - θ a) (u a)`. This
is the form of a renormalisation-group evolution equation at leading order, where `b` is
proportional to the running coupling and `θ` is the integrated coupling.

Existence is the chain rule for the orbits of `S`, `hasDerivWithinAt_realOperator_comp`. Uniqueness
follows the argument for a constant rate,
`TauCeti.Semigroups.IsClassicalSolution.eq_realOperator`: the interpolation
`s ↦ S (θ t - θ s) (u s)` between the two sides has zero derivative. The rate may vanish, so the
equation cannot in general be reduced to the one with constant rate by inverting `θ`. It may also be
negative: it is only assumed that `θ` does not exceed its final value, since `S` runs forward in the
remaining time `θ t - θ s`. For a bounded operator, which also generates the evolution backwards in
time, no condition on the sign is needed.

## Main results

* `ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_smul`: for a bounded operator `B`, a
  solution of `u' = b • B u` on `[a, t]` satisfies `u t = exp ((θ t - θ a) • B) (u a)`.

In the namespace `TauCeti.Semigroups.StronglyContinuousSemigroup`:

* `eq_realOperator_sub_of_hasDerivWithinAt_smul`: a solution of `u' = b • A u` on `[a, t]` satisfies
  `u t = S (θ t - θ a) (u a)`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Section II.6.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (S : StronglyContinuousSemigroup X) {θ b : ℝ → ℝ} {a t : ℝ}

/-- For a solution of `u' = b • A u`, the interpolation `r ↦ S (θ t - θ r) (u r)` has zero right
derivative before the time `t`. -/
private theorem hasDerivWithinAt_interpolate {u : ℝ → X} {y : X} {s c : ℝ} (hst : s < t)
    (hθm : ∀ r ∈ Icc s t, θ r ≤ θ t) (hθ : HasDerivWithinAt θ c (Ici s) s)
    (hgraph : (u s, y) ∈ S.generator.graph) (hu : HasDerivWithinAt u (c • y) (Ici s) s) :
    HasDerivWithinAt (fun r => S.realOperator (θ t - θ r) (u r)) 0 (Ici s) s := by
  have hs : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have hθt : HasDerivWithinAt (fun r => θ t - θ r) (-c) (Icc s t) s :=
    (hθ.mono Icc_subset_Ici_self).const_sub (θ t)
  have horbit := S.hasDerivWithinAt_realOperator_comp hgraph hθt
    (fun r hr => sub_nonneg.2 (hθm r hr)) hs
  -- The operators are bounded near `s`, since `θ t - θ r` is close to `θ t - θ s` there.
  obtain ⟨C, -, hC⟩ := S.exists_norm_realOperator_le (θ t - θ s + 1)
  have h := horbit.clm_apply_of_tendsto (hu.mono Icc_subset_Ici_self)
    (((S.continuous_realOperator_apply (c • y)).tendsto _).comp hθt.continuousWithinAt)
    ((hθt.continuousWithinAt.eventually_lt_const (lt_add_one _)).mono fun r hr => hC _ hr.le)
  exact HasDerivWithinAt.mono_of_mem_nhdsWithin (by simpa using h) (Icc_mem_nhdsGE hst)

/-- **Uniqueness for the Cauchy problem with a time-dependent rate.** Let `θ` be continuous on
`[a, t]` and at most `θ t` there, with right derivative `b s` at every `s ∈ [a, t)`, and let `u` be
continuous on `[a, t]` and solve `u' s = b s • A (u s)` on `[a, t)`, where `v s = A (u s)` for the
generator `A` of `S`. Then `u t = S (θ t - θ a) (u a)`. -/
theorem eq_realOperator_sub_of_hasDerivWithinAt_smul {u v : ℝ → X} (hat : a ≤ t)
    (hθc : ContinuousOn θ (Icc a t)) (hθm : ∀ r ∈ Icc a t, θ r ≤ θ t)
    (hθ : ∀ s ∈ Ico a t, HasDerivWithinAt θ (b s) (Ici s) s) (huc : ContinuousOn u (Icc a t))
    (hgraph : ∀ s ∈ Ico a t, (u s, v s) ∈ S.generator.graph)
    (hu : ∀ s ∈ Ico a t, HasDerivWithinAt u (b s • v s) (Ici s) s) :
    u t = S.realOperator (θ t - θ a) (u a) := by
  have ht : t ∈ Icc a t := right_mem_Icc.2 hat
  have h := constant_of_has_deriv_right_zero
    (S.continuousOn_realOperator_apply (continuousOn_const.sub hθc) huc)
    (fun s hs => S.hasDerivWithinAt_interpolate hs.2
      (fun r hr => hθm r ⟨hs.1.trans hr.1, hr.2⟩) (hθ s hs) (hgraph s hs) (hu s hs)) t ht
  simpa using h

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-- **Uniqueness for a bounded generator with a time-dependent rate.** Let `θ` be continuous on `[a,
t]` with right derivative `b s` at every `s ∈ [a, t)`, and let `u` be continuous on `[a, t]` and
solve `u' s = b s • B (u s)` on `[a, t)` for a bounded operator `B`. Then `u t = exp ((θ t - θ a) •
B) (u a)`. The rate may have any sign. -/
theorem ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_smul {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (B : Y →L[ℝ] Y) {θ b : ℝ → ℝ}
    {u : ℝ → Y} {a t : ℝ} (hat : a ≤ t) (hθc : ContinuousOn θ (Icc a t))
    (hθ : ∀ s ∈ Ico a t, HasDerivWithinAt θ (b s) (Ici s) s) (huc : ContinuousOn u (Icc a t))
    (hu : ∀ s ∈ Ico a t, HasDerivWithinAt u (b s • B (u s)) (Ici s) s) :
    u t = NormedSpace.exp ((θ t - θ a) • B) (u a) := by
  have hexp (s : ℝ) (hs : s ∈ Ico a t) :
      HasDerivWithinAt (fun r => NormedSpace.exp ((θ t - θ r) • B))
        (-b s • (NormedSpace.exp ((θ t - θ s) • B) * B)) (Ici s) s := by
    have h : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B))
        (NormedSpace.exp ((θ t - θ s) • B) * B) (θ t - θ s) := hasDerivAt_exp_smul_const B _
    exact h.scomp_hasDerivWithinAt s ((hθ s hs).const_sub (θ t))
  have hcont : ContinuousOn (fun r => NormedSpace.exp ((θ t - θ r) • B)) (Icc a t) :=
    (differentiable_exp_smul_const ℝ B).continuous.comp_continuousOn (continuousOn_const.sub hθc)
  have h := constant_of_has_deriv_right_zero (hcont.clm_apply huc)
    (fun s hs => ((hexp s hs).clm_apply (hu s hs)).congr_deriv (by simp [mul_apply_eq_comp])) t
    (right_mem_Icc.2 hat)
  simpa using h
