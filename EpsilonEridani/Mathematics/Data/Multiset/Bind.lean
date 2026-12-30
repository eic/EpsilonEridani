/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Prod.Basic

/-!
# Collecting tagged multiset families

Mapping the two components of a tagged label commutes with collecting the members of a
multiset-indexed family when the index map preserves the tags and transports each member.
-/

public section

namespace EpsilonEridani.Multiset

/-- Reindexing tagged multisets commutes with mapping each family member's labels. -/
theorem map_prodMap_bind_map {A B C D P Q : Type*} {s : Multiset A} (i : A → B)
    (ends : A → Multiset P) (ends' : B → Multiset Q) (tag : A → C) (tag' : B → D)
    (source : C → D) (label : P → Q)
    (ht : ∀ a ∈ s, source (tag a) = tag' (i a))
    (he : ∀ a ∈ s, (ends a).map label = ends' (i a)) :
    (s.bind fun a => (ends a).map fun p => (tag a, p)).map (Prod.map source label) =
      (s.map i).bind fun b => (ends' b).map fun p => (tag' b, p) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a ha => ?_
  rw [← he a ha]
  simp only [Multiset.map_map, Function.comp_def, Prod.map_apply', ht a ha]

end EpsilonEridani.Multiset
