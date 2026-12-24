/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Limits of real powers from continuity

* `Real.tendsto_one_sub_rpow_nhdsLT_one`: a positive power of `1 - x` vanishes as `x → 1⁻`. This
  is the limit by which a density behaving as `(1 - x)^β` near the endpoint of the momentum
  fraction is seen to vanish there.
-/

public section

open Filter Topology

namespace Real

/-- A positive power of `1 - x` vanishes as `x → 1⁻`. -/
theorem tendsto_one_sub_rpow_nhdsLT_one {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => (1 - x) ^ β) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun x : ℝ => (1 - x) ^ β :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hβ.le
  have h1 := hc.tendsto 1
  rw [sub_self, zero_rpow hβ.ne'] at h1
  exact h1.mono_left nhdsWithin_le_nhds

end Real
