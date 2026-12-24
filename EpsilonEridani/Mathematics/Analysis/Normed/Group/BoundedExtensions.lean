/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact

/-!
# Bounds on a half-open interval from a bound at the open endpoint

A function continuous on an open interval `(a, b)` is bounded on each compact subinterval
(`IsCompact.exists_bound_of_continuousOn`), but not in general up to the endpoint `b`. If it is
also bounded as `x → b⁻`, the two bounds combine into one on every half-open interval `[c, b)`
with `a < c` (`ContinuousOn.exists_bound_Ico_of_isBoundedUnder`). Such a uniform bound is what a
dominated integrand needs when the argument of the function approaches the open endpoint.
-/

public section

open Filter Set Topology

/-- A function continuous on `(a, b)` and bounded in norm as `x → b⁻` is bounded in norm on
`[c, b)` for every `c > a`. -/
theorem ContinuousOn.exists_bound_Ico_of_isBoundedUnder {α E : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [CompactIccSpace α] [SeminormedAddCommGroup E]
    {f : α → E} {a b c : α} (hf : ContinuousOn f (Ioo a b))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[<] b) fun x => ‖f x‖) (hac : a < c) :
    ∃ C, ∀ x ∈ Ico c b, ‖f x‖ ≤ C := by
  rcases le_or_gt b c with hbc | hcb
  · exact ⟨0, fun x hx => absurd (hx.1.trans_lt hx.2) hbc.not_gt⟩
  obtain ⟨C₁, hC₁⟩ := hb
  obtain ⟨d, hdb, hdC⟩ :=
    (mem_nhdsLT_iff_exists_Ioo_subset' (hac.trans hcb)).1 (eventually_map.1 hC₁)
  have hK : Icc c (max d c) ⊆ Ioo a b := fun x hx =>
    ⟨hac.trans_le hx.1, hx.2.trans_lt (max_lt hdb hcb)⟩
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono hK)
  refine ⟨max C₁ C₂, fun x hx => ?_⟩
  rcases le_or_gt x (max d c) with h | h
  · exact (hC₂ x ⟨hx.1, h⟩).trans (le_max_right _ _)
  · exact (hdC ⟨(le_max_left _ _).trans_lt h, hx.2⟩).trans (le_max_left _ _)
