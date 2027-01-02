/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Order.Filter.Finite
import EpsilonEridani.Mathematics.Data.Multiset.OffDiag

/-!
# Eventual properties of pairs in finite multisets

An eventual property for each pair at distinct positions holds eventually for all such
pairs at once.
-/

public section

namespace EpsilonEridani

open Filter

/-- Eventual statements about a pair at distinct positions and its remainder in a finite
multiset hold eventually for all such decompositions at once. -/
@[simp]
theorem eventually_all_multiset_cons_cons {α X : Type*} {l : Filter X} {s : Multiset α}
    {q : X → α → α → Multiset α → Prop} :
    (∀ᶠ x in l, ∀ a b r, a ::ₘ b ::ₘ r = s → q x a b r) ↔
      ∀ a b r, a ::ₘ b ::ₘ r = s → ∀ᶠ x in l, q x a b r := by
  classical
  refine ⟨fun h a b r hr => h.mono fun x hx => hx a b r hr, fun h => ?_⟩
  have hp := (Filter.eventually_all_finset s.offDiagFinset
    (p := fun p x => ∀ r, p.1 ::ₘ p.2 ::ₘ r = s → q x p.1 p.2 r)).2 fun (a, b) hp => by
      obtain ⟨r, hr⟩ := Multiset.mem_offDiagFinset.1 hp
      refine (h a b r hr).mono fun x hx r' hr' => ?_
      have hre : r = r' := by
        simpa only [Multiset.cons_inj_right] using hr.trans hr'.symm
      exact hre ▸ hx
  exact hp.mono fun x hx a b r hr => hx (a, b) (Multiset.mem_offDiagFinset.2 ⟨r, hr⟩) r hr

end EpsilonEridani
