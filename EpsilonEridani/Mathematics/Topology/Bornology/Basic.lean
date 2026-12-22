/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Bornology.Basic

/-!
# Bounded invariant sets confine orbits

A family of maps `T i` that leaves a bounded set `C` invariant keeps every orbit `i ↦ T i a` from a
point `a ∈ C` inside `C`, so the orbit is bounded. Contrapositively, a family with an unbounded
orbit from a point of a bounded set does not leave that set invariant. This is the form in which
growth of a single trajectory rules out the invariance of a bounded constraint set, such as the
set of amplitudes satisfying a unitarity bound.

## Main results

* `Bornology.IsBounded.not_forall_mapsTo_of_not_isBounded_range`: a bounded set is not invariant
  under a family of maps with an unbounded orbit from one of its points.
-/

public section

open Set

namespace Bornology.IsBounded

variable {α ι : Type*} [Bornology α] {C : Set α} {T : ι → α → α} {a : α}

/-- A bounded set `C` is not invariant under a family of maps `T i` whose orbit `i ↦ T i a` from a
point `a ∈ C` is unbounded: an invariant `C` would contain the orbit. -/
theorem not_forall_mapsTo_of_not_isBounded_range (hC : IsBounded C) (ha : a ∈ C)
    (hT : ¬IsBounded (range fun i ↦ T i a)) : ¬∀ i, MapsTo (T i) C C := fun h ↦
  hT (hC.subset (range_subset_iff.2 fun i ↦ h i ha))

end Bornology.IsBounded
