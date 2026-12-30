/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic
import EpsilonEridani.Mathematics.Analysis.Semigroups.Generator.OrbitDerivativeExtensions
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# The Cauchy problem with a time-dependent rate

Let `A` be the generator of a strongly continuous semigroup `S`. The equation
`u' t = b t • A (u t)`, in which a scalar rate `b` multiplies a fixed generator, is solved by a
change of time: if `θ` is a primitive of `b`, its solutions are `u t = S (θ t - θ a) (u a)`. This
is the form of a renormalisation-group evolution equation at leading order, where `b` is
proportional to the running coupling and `θ` is the integrated coupling.

Existence is the chain rule for the orbits of `S`. Uniqueness follows the argument for a constant
rate, `TauCeti.Semigroups.IsClassicalSolution.eq_realOperator`: the interpolation
`s ↦ S (θ t - θ s) (u s)` between the two sides has zero derivative. The rate may vanish, so the
equation cannot in general be reduced to the one with constant rate by inverting `θ`; it is only
assumed that `θ` does not decrease, since `S` runs forward in time.

## Main results

In the namespace `TauCeti.Semigroups.StronglyContinuousSemigroup`:

* `hasDerivWithinAt_realOperator_comp`: the derivative of the orbit `t ↦ S (θ t) x`.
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

/-- **The orbit in a changed time.** Let `(x, y)` lie in the graph of the generator of `S`. If `θ`
is non-negative on `s` and has derivative `c` within `s` at `t ∈ s`, then `r ↦ S (θ r) x` has
derivative `c • S (θ t) y` within `s` at `t`. -/
theorem hasDerivWithinAt_realOperator_comp {x y : X} (hxy : (x, y) ∈ S.generator.graph)
    {s : Set ℝ} {c : ℝ} (hθ : HasDerivWithinAt θ c s t) (h0 : ∀ r ∈ s, 0 ≤ θ r) (ht : t ∈ s) :
    HasDerivWithinAt (fun r => S.realOperator (θ r) x) (c • S.realOperator (θ t) y) s t :=
  (S.hasDerivWithinAt_realOperator_of_mem_graph_generator hxy (h0 t ht)).scomp t hθ h0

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
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ (Icc_mem_nhdsGE hst)
  have hquot := hu.mono (Icc_subset_Ici_self : Icc s t ⊆ Ici s)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hquot horbit ⊢
  -- The operator moves with the slope of `u`; its own slope is taken at the fixed vector `u s`.
  have hsum := (S.tendsto_realOperator_apply
    (hθt.continuousWithinAt.mono sdiff_subset) hquot).add horbit
  rw [map_smul, neg_smul, add_neg_cancel] at hsum
  refine hsum.congr fun r => ?_
  simp only [slope_def_module, map_smul, map_sub, smul_sub]
  abel

/-- **Uniqueness for the Cauchy problem with a time-dependent rate.** Let `θ` be continuous and
non-decreasing on `[a, t]` with right derivative `b s` at every `s ∈ [a, t)`, and let `u` be
continuous on `[a, t]` and solve `u' s = b s • A (u s)` on `[a, t)`, where `v s = A (u s)` for the
generator `A` of `S`. Then `u t = S (θ t - θ a) (u a)`. -/
theorem eq_realOperator_sub_of_hasDerivWithinAt_smul {u v : ℝ → X} (hat : a ≤ t)
    (hθc : ContinuousOn θ (Icc a t)) (hθm : MonotoneOn θ (Icc a t))
    (hθ : ∀ s ∈ Ico a t, HasDerivWithinAt θ (b s) (Ici s) s) (huc : ContinuousOn u (Icc a t))
    (hgraph : ∀ s ∈ Ico a t, (u s, v s) ∈ S.generator.graph)
    (hu : ∀ s ∈ Ico a t, HasDerivWithinAt u (b s • v s) (Ici s) s) :
    u t = S.realOperator (θ t - θ a) (u a) := by
  have ht : t ∈ Icc a t := right_mem_Icc.2 hat
  have h := constant_of_has_deriv_right_zero
    (S.continuousOn_realOperator_apply (continuousOn_const.sub hθc) huc)
    (fun s hs => S.hasDerivWithinAt_interpolate hs.2
      (fun r hr => hθm ⟨hs.1.trans hr.1, hr.2⟩ ht hr.2) (hθ s hs) (hgraph s hs) (hu s hs)) t ht
  simpa using h

end TauCeti.Semigroups.StronglyContinuousSemigroup
