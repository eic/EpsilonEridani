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
A filter identity partitions the index multiset when collecting members in stages.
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

/-- A filter splits into its parts satisfying and failing a second predicate, if every element
failing the second predicate passes the filter. -/
theorem filter_and_add_filter_not {α : Type*} {m : Multiset α} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ m, ¬p a → q a) :
    m.filter (fun a => p a ∧ q a) + m.filter (fun a => ¬p a) = m.filter q := by
  rw [← Multiset.filter_filter]
  have hq : (m.filter (fun a => ¬p a)).filter q = m.filter (fun a => ¬p a) :=
    Multiset.filter_eq_self.mpr fun a ha =>
      h a (Multiset.mem_filter.mp ha).1 (Multiset.mem_filter.mp ha).2
  rw [← hq, Multiset.filter_comm q, Multiset.filter_add_not]

end EpsilonEridani.Multiset
