/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Orbits of a semigroup through the graph of its generator

An evolution equation `u' = A u` is often known through pairs `(x, y)` in the graph of the generator
`A`, for example when `A` is identified as a Fourier or Mellin multiplier. The lemmas below state
the invariance of the graph and the differentiability of the orbits, also in a changed time, in
terms of such pairs, with no reference to the domain of `A` as a subtype.

## Main results

In the namespace `TauCeti.Semigroups.StronglyContinuousSemigroup`:

* `realOperator_mem_graph_generator`: if `y = A x`, then `S t y = A (S t x)`.
* `hasDerivWithinAt_realOperator_of_mem_graph_generator`: if `y = A x`, then the orbit `t ↦ S t x`
  has derivative `S t y` within `[0, ∞)`.
* `hasDerivWithinAt_realOperator_comp`: the derivative of the orbit `t ↦ S (θ t) x` in a changed
  time `θ`.
-/

public section

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X)
  {x y : X}

/-- The graph of the generator is invariant under the semigroup. -/
theorem realOperator_mem_graph_generator (h : (x, y) ∈ S.generator.graph) (t : ℝ) :
    (S.realOperator t x, S.realOperator t y) ∈ S.generator.graph := by
  obtain ⟨z, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  have hz : (z : X) ∈ S.domain := S.generator_domain.le z.property
  have ht : S.realOperator t z ∈ S.generator.domain :=
    S.generator_domain.ge (S.realOperator_mem_domain hz)
  exact (LinearPMap.mem_graph_iff _).2
    ⟨⟨S.realOperator t z, ht⟩, rfl, S.realOperator_generator_map (s := t) ⟨z, hz⟩⟩

/-- For a pair `(x, y)` in the graph of the generator, the orbit of `x` is differentiable within
`[0, ∞)`, and its derivative is the orbit of `y`. -/
theorem hasDerivWithinAt_realOperator_of_mem_graph_generator [CompleteSpace X]
    (h : (x, y) ∈ S.generator.graph) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => S.realOperator s x) (S.realOperator t y) (Set.Ici 0) t := by
  obtain ⟨z, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  have hz : (z : X) ∈ S.domain := S.generator_domain.le z.property
  have hd := S.realOperator_hasDerivWithinAt_Ici ⟨z, hz⟩ ht
  rwa [S.realOperator_generator_map (s := t) ⟨z, hz⟩] at hd

/-- **The orbit in a changed time.** Let `(x, y)` lie in the graph of the generator of `S`. If `θ`
is non-negative on `s` and has derivative `c` within `s` at `t ∈ s`, then `r ↦ S (θ r) x` has
derivative `c • S (θ t) y` within `s` at `t`. -/
theorem hasDerivWithinAt_realOperator_comp [CompleteSpace X]
    (hxy : (x, y) ∈ S.generator.graph) {θ : ℝ → ℝ} {s : Set ℝ} {c t : ℝ}
    (hθ : HasDerivWithinAt θ c s t) (h0 : ∀ r ∈ s, 0 ≤ θ r) (ht : t ∈ s) :
    HasDerivWithinAt (fun r => S.realOperator (θ r) x) (c • S.realOperator (θ t) y) s t :=
  (S.hasDerivWithinAt_realOperator_of_mem_graph_generator hxy (h0 t ht)).scomp t hθ h0

end TauCeti.Semigroups.StronglyContinuousSemigroup
