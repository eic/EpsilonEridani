/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Order.MinPair
public import Mathlib.Topology.Order.OrderClosed
import EpsilonEridani.Mathematics.Order.Filter.Finite

/-!
# Stability of the minimizing pair

Under convergence of the pair costs on a finite multiset of trajectories, a unique minimizing
pair at the limit eventually has strictly lower cost than every different unordered pair of
trajectories, provided neither limiting endpoint occurs among the remaining limiting entries.
-/

public section

namespace EpsilonEridani

open Filter Topology

variable {V C : Type*} [LinearOrder C] [TopologicalSpace C] [OrderClosedTopology C]

/-- If every pair cost converges, a unique minimizing pair with separated endpoints at the
limit is eventually strictly cheaper than every different unordered pair of trajectories. -/
theorem IsMinPairUnique.eventually_lt_of_map_eq_of_ne {X : Type*} {L : Filter X} {x₀ : X}
    {a b : X → V} {r : Multiset (X → V)} {P : Multiset V} {d : V → V → C}
    (huniq : IsMinPairUnique d P)
    (hP : (a ::ₘ b ::ₘ r).map (fun f => f x₀) = P)
    (ha : a x₀ ∉ r.map (fun f => f x₀)) (hb : b x₀ ∉ r.map (fun f => f x₀))
    (hmin : ∀ c e r', c ::ₘ e ::ₘ r' = P → d (a x₀) (b x₀) ≤ d c e)
    (hlim : ∀ c e r', c ::ₘ e ::ₘ r' = a ::ₘ b ::ₘ r →
      Tendsto (fun x => d (c x) (e x)) L (𝓝 (d (c x₀) (e x₀)))) :
    ∀ᶠ x in L, ∀ c e r', c ::ₘ e ::ₘ r' = a ::ₘ b ::ₘ r → s(a, b) ≠ s(c, e) →
      d (a x) (b x) < d (c x) (e x) := by
  apply eventually_all_multiset_cons_cons.2
  intro c e r' hr
  by_cases he : s(a, b) = s(c, e)
  · exact .of_forall fun _ hne => (hne he).elim
  exact ((hlim a b r rfl).eventually_lt (hlim c e r' hr)
    (huniq.lt_of_map_eq_of_ne hP ha hb hmin hr he)).mono fun _ hx _ => hx

end EpsilonEridani
