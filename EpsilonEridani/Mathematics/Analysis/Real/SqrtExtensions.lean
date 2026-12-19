/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# `√(-t)` as `t → 0⁻`

The substitution `u = √(-t)` turns a one-sided limit in a non-positive variable `t` (a momentum
transfer, say) into a limit in a positive variable: as `t → 0⁻`, `√(-t) → 0⁺`
(`Real.tendsto_sqrt_neg_nhdsLT_zero`).
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- As `t → 0⁻`, `√(-t) → 0⁺`. -/
theorem tendsto_sqrt_neg_nhdsLT_zero : Tendsto (fun t : ℝ => √(-t)) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_sqrt.comp continuous_neg).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    exact sqrt_pos.2 (neg_pos.2 ht)

end Real
