/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The norm on a closed set compared with the distance to a point outside it

For a point `w` outside a closed set `S`, the distance `‖x - z‖` from `x ∈ S` to a point `z` near
`w` is bounded below, and it grows like `‖x‖` when `x` is far away. Hence `‖x‖ ≤ C * ‖x - z‖` with
one constant `C` for all `x ∈ S` and all `z` near `w` (`IsClosed.exists_norm_le_mul_norm_sub`). This
is the uniform bound that dominates a kernel such as `x / (x - z)`.
-/

public section

open Filter Topology

/-- Near a point `w` outside a closed set `S`, `‖x‖` is at most a fixed multiple of `‖x - z‖`,
uniformly for `x ∈ S`. -/
theorem IsClosed.exists_norm_le_mul_norm_sub {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    {w : E} (hS : IsClosed S) (hw : w ∉ S) :
    ∃ C ≥ 0, ∀ᶠ z in 𝓝 w, ∀ x ∈ S, ‖x‖ ≤ C * ‖x - z‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl w hw
  refine ⟨1 + (‖w‖ + δ) / (δ / 2), by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds w (half_pos hδ)] with z hz x hx
  have hzw : ‖z - w‖ < δ / 2 := by rwa [← dist_eq_norm]
  have hxw : δ ≤ ‖x - w‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp fun h ↦ hball h hx
  have hxz : δ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub x z w]
  have hz' : ‖z‖ ≤ ‖w‖ + δ := by linarith [norm_le_norm_add_norm_sub' z w]
  calc ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
    _ ≤ ‖x - z‖ + (‖w‖ + δ) / (δ / 2) * (δ / 2) := by
        rw [div_mul_cancel₀ _ (half_pos hδ).ne']
        gcongr
    _ ≤ (1 + (‖w‖ + δ) / (δ / 2)) * ‖x - z‖ := by
        rw [add_mul, one_mul]
        gcongr
