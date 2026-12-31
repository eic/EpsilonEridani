/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Logic.Embedding.Set
public import Mathlib.Data.Set.Inclusion

/-!
# Embeddings of subsets

Applying the embedding induced by a subset relation agrees with subtype inclusion, so
lemmas about inclusion also apply to values of the embedding.
-/

public section

namespace EpsilonEridani.Set

/-- Applying the subset embedding gives the subtype inclusion. -/
@[simp]
theorem embeddingOfSubset_apply {α : Type*} {s t : Set α} (h : s ⊆ t) (x : s) :
    Set.embeddingOfSubset s t h x = Set.inclusion h x := (rfl)

end EpsilonEridani.Set
