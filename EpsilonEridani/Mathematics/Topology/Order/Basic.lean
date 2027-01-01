/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Order.Basic

/-!
# Neighbourhoods and short intervals in order topologies

A property of pairs that holds near `(a, a)` holds on the square `[a, ε) × [a, ε)` for all `ε` close
to `a` (`eventually_forall_mem_Ico_forall_mem_Ico`). This turns a limit in two small parameters into
a statement uniform in both, controlled by a single bound `ε`.
-/

public section

namespace EpsilonEridani

open Filter Set
open scoped Topology

/-- If a property of pairs holds near `(a, a)`, then for all `ε` close to `a` it holds for all pairs
of points of `[a, ε)`. -/
theorem eventually_forall_mem_Ico_forall_mem_Ico {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderTopology α] {a : α} {P : α × α → Prop} (h : ∀ᶠ x in 𝓝 (a, a), P x) :
    ∀ᶠ ε in 𝓝 a, ∀ c ∈ Ico a ε, ∀ d ∈ Ico a ε, P (c, d) := by
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h
  obtain ⟨t, ht, h⟩ := h
  have hsub : ∀ᶠ ε in 𝓝 a, Ico a ε ⊆ t :=
    (tendsto_const_nhds.Ico tendsto_id).eventually (eventually_smallSets_subset.2 ht)
  exact hsub.mono fun ε hε c hc d hd => h c (hε hc) d (hε hd)

end EpsilonEridani
