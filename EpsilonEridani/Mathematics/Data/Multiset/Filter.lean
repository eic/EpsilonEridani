/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Multiset.Filter

/-!
# Filtering through a multiset map

A filter can be transported through a multiset map when its predicate is pulled back.
-/

public section

namespace EpsilonEridani.Multiset

/-- Mapping a filtered multiset agrees with filtering its image when the predicates correspond. -/
theorem map_filter_of_iff {A B : Type*} (f : A → B) (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] (hf : ∀ x, p x ↔ q (f x)) (s : Multiset A) :
    (s.filter p).map f = (s.map f).filter q := by
  rw [Multiset.filter_map]
  exact congrArg (Multiset.map f) (Multiset.filter_congr fun x _ => hf x)

end EpsilonEridani.Multiset
