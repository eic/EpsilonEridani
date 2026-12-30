/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending an equality of functions to a point of the closure

Two functions that are equal on a set are equal on its closure when both are continuous
(`Set.EqOn.closure`). At a single point of the closure it is enough that both are continuous there
within the set (`Set.EqOn.eq_of_mem_closure`).
-/

public section

/-- Two functions that are equal on a set `s` are equal at every point of its closure at which both
are continuous within `s`. -/
theorem Set.EqOn.eq_of_mem_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} {s : Set X} {x : X} (h : EqOn f g s) (hx : x ∈ closure s)
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x) : f x = g x :=
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  tendsto_nhds_unique_of_eventuallyEq hf.tendsto hg.tendsto
    (h.eventuallyEq_of_mem self_mem_nhdsWithin)
