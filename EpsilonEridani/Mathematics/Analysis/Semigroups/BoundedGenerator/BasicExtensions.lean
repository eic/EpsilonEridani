/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# The graph of a bounded generator

TauCeti's `StronglyContinuousSemigroup.ofBounded B` is the semigroup `t ↦ exp (t B)` of a bounded
operator `B`, and its generator is `B` with full domain. This file states that as a
characterisation of the graph of the generator.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_graph_generator_ofBounded_iff`: a pair
  `(x, y)` lies in the graph of the generator exactly when `y = B x`.
-/

public section

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The graph of the generator `B` of the semigroup `t ↦ exp (t B)` of a bounded operator `B` is the
graph of `B`. -/
theorem mem_graph_generator_ofBounded_iff {B : Y →L[ℝ] Y} {x y : Y} :
    (x, y) ∈ (ofBounded B).generator.graph ↔ y = B x := by
  rw [ofBounded_generator, LinearPMap.mem_graph_iff]
  refine ⟨?_, fun h => ⟨⟨x, Submodule.mem_top⟩, rfl, h.symm⟩⟩
  rintro ⟨z, hz, hy⟩
  obtain rfl : (z : Y) = x := hz
  exact hy.symm

end TauCeti.Semigroups.StronglyContinuousSemigroup
