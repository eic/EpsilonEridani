/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Topology.Separation.Basic

/-!
# Eventual equality to a constant at closure points

In a `T1` space, eventual equality to a constant along a set extends to a closure point
whenever the function is continuous within the set there.
-/

public section

open Filter Topology

namespace EpsilonEridani

/-- A function continuous within a set at a closure point takes the constant value it
eventually takes along that set near the point. -/
theorem ContinuousWithinAt.eq_const_of_mem_closure_of_eventually
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {f : X → Y} {s : Set X} {x : X} {c : Y}
    (h : ContinuousWithinAt f s x) (hx : x ∈ closure s)
    (hc : ∀ᶠ y in 𝓝[s] x, f y = c) : f x = c := by
  have : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact Set.mem_singleton_iff.mp (isClosed_singleton.mem_of_tendsto h hc)

end EpsilonEridani
