/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd

/-!
# Convergence of pair costs in a multiset

In clustering, the minimizing pair models the closest pair available for a merge. Convergence of
the costs along trajectories allows one to rule out pairs whose limiting cost is above the minimum.
-/

public section

namespace EpsilonEridani

open Filter Topology

/-- A continuous pair cost along two trajectories at distinct positions converges
to the cost of their limiting values. -/
theorem tendsto_pairCost_of_continuousAt {X V C : Type*} {L : Filter X}
    [TopologicalSpace V] [TopologicalSpace C] {d : V → V → C}
    {P : Multiset (X → V)} {x₀ : X}
    (ht : ∀ a ∈ P, Tendsto a L (𝓝 (a x₀)))
    (hc : ∀ a b r, a ::ₘ b ::ₘ r = P.map (fun f => f x₀) →
      ContinuousAt (fun p : V × V => d p.1 p.2) (a, b))
    (a b : X → V) (r : Multiset (X → V)) (hr : a ::ₘ b ::ₘ r = P) :
    Tendsto (fun x => d (a x) (b x)) L (𝓝 (d (a x₀) (b x₀))) := by
  have ha : a ∈ P := hr ▸ Multiset.mem_cons_self _ _
  have hb : b ∈ P := hr ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hr₀ : a x₀ ::ₘ b x₀ ::ₘ r.map (fun f => f x₀) = P.map (fun f => f x₀) := by
    simpa only [Multiset.map_cons] using congrArg (Multiset.map (fun f => f x₀)) hr
  exact (hc _ _ _ hr₀).tendsto.comp ((ht a ha).prodMk_nhds (ht b hb))

end EpsilonEridani
