/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic

/-!
# Neighbourhoods and short intervals in order topologies

A property of pairs that holds near `(a, a)` holds on the square `[a, ε) × [a, ε)` for all `ε` close
to `a` (`eventually_forall_mem_Ico_forall_mem_Ico`). This turns a limit in two small parameters into
a statement uniform in both, controlled by a single bound `ε`.

A set of real numbers is an interval near `τ` if its intersection with a ball around `τ` is
order-connected. Intervals (`exists_ordConnected_inter_ball_of_ordConnected`) and neighbourhoods of
`τ` (`exists_ordConnected_inter_ball_of_mem_nhds`) have this property.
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

/-- An interval, stated as an order-connected set, is an interval near every point. -/
theorem exists_ordConnected_inter_ball_of_ordConnected {T : Set ℝ} (hT : T.OrdConnected) (τ : ℝ) :
    ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected :=
  ⟨1, one_pos, hT.inter (Real.ball_eq_Ioo τ 1 ▸ ordConnected_Ioo)⟩

/-- A neighbourhood of `τ` is an interval near `τ`: it contains a ball around `τ`. -/
theorem exists_ordConnected_inter_ball_of_mem_nhds {T : Set ℝ} {τ : ℝ} (hT : T ∈ 𝓝 τ) :
    ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected :=
  (Metric.mem_nhds_iff.1 hT).imp fun δ => And.imp_right fun h => by
    rw [inter_eq_right.2 h, Real.ball_eq_Ioo]; exact ordConnected_Ioo

end EpsilonEridani
