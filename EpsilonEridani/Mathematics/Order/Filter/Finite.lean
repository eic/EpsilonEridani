/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Order.Filter.Finite
public import EpsilonEridani.Mathematics.Data.Multiset.AddSub

/-!
# Eventual properties of pairs in finite multisets

An eventual property for each pair at distinct positions holds eventually for all such
pairs at once.
-/

public section

namespace EpsilonEridani

open Filter

/-- Eventual statements about each pair of a finite multiset hold eventually for all
pairs at distinct positions at once. -/
@[simp]
theorem eventually_forall_multisetOffDiag {α X : Type*} {l : Filter X} {s : Multiset α}
    {q : X → α → α → Prop} :
    (∀ᶠ x in l, ∀ a b r, a ::ₘ b ::ₘ r = s → q x a b) ↔
      ∀ a b r, a ::ₘ b ::ₘ r = s → ∀ᶠ x in l, q x a b := by
  classical
  refine ⟨fun h a b r hr => h.mono fun x hx => hx a b r hr, fun h => ?_⟩
  have hp := (Filter.eventually_all_finset (multisetOffDiagFinset s)
    (p := fun p x => q x p.1 p.2)).2 fun (a, b) hp =>
      (mem_multisetOffDiagFinset.1 hp).elim (h a b)
  exact hp.mono fun x hx a b r hr => hx (a, b) (mem_multisetOffDiagFinset.2 ⟨r, hr⟩)

end EpsilonEridani
