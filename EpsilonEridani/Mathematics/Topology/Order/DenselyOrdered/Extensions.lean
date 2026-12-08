/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Extensions for order-connected sets in densely ordered linear orders

Mathlib proves that a neighbourhood of a point contains a closed interval that is itself a
neighbourhood of the point (`exists_Icc_mem_subset_of_mem_nhds`). This file combines it with
order-connectedness:

* `Set.OrdConnected.exists_Icc_subset_mem_Ioo`: an order-connected set that is a neighbourhood of
  two points contains a closed interval whose interior contains both.

A preconnected set in an order-closed linear order is order-connected
(`IsPreconnected.ordConnected`), and an open set is a neighbourhood of each of its points
(`IsOpen.mem_nhds`), so this applies in particular to open connected sets. This is the
shape in which uniqueness theorems for ordinary differential equations stated on a compact
interval, such as `ODE_solution_unique_of_mem_Icc`, are applied on an open connected domain.
-/

@[expose] public section

open Set Topology

namespace EpsilonEridani

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α] [DenselyOrdered α]
  [NoMinOrder α] [NoMaxOrder α]

/-- An order-connected set that is a neighbourhood of two points contains a closed interval whose
interior contains both. -/
theorem _root_.Set.OrdConnected.exists_Icc_subset_mem_Ioo {s : Set α} {x y : α}
    (hs : s.OrdConnected) (hx : s ∈ 𝓝 x) (hy : s ∈ 𝓝 y) :
    ∃ a b : α, Icc a b ⊆ s ∧ x ∈ Ioo a b ∧ y ∈ Ioo a b := by
  obtain ⟨a₁, b₁, -, hn₁, hsub₁⟩ := exists_Icc_mem_subset_of_mem_nhds hx
  obtain ⟨a₂, b₂, -, hn₂, hsub₂⟩ := exists_Icc_mem_subset_of_mem_nhds hy
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hn₁ hn₂
  have hmin : min a₁ a₂ ∈ s := by
    rcases min_choice a₁ a₂ with h | h <;> rw [h]
    exacts [hsub₁ (left_mem_Icc.2 (hn₁.1.trans hn₁.2).le),
      hsub₂ (left_mem_Icc.2 (hn₂.1.trans hn₂.2).le)]
  have hmax : max b₁ b₂ ∈ s := by
    rcases max_choice b₁ b₂ with h | h <;> rw [h]
    exacts [hsub₁ (right_mem_Icc.2 (hn₁.1.trans hn₁.2).le),
      hsub₂ (right_mem_Icc.2 (hn₂.1.trans hn₂.2).le)]
  exact ⟨_, _, hs.out hmin hmax,
    ⟨(min_le_left _ _).trans_lt hn₁.1, hn₁.2.trans_le (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans_lt hn₂.1, hn₂.2.trans_le (le_max_right _ _)⟩⟩

end EpsilonEridani
