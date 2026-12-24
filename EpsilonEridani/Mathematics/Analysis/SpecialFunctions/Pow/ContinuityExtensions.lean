/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Limits of real powers from continuity

* `Real.tendsto_one_sub_rpow_nhds_one`: a positive power of `1 - x` vanishes as `x → 1`. This
  is the limit by which a density behaving as `(1 - x)^β` near the endpoint of the momentum
  fraction is seen to vanish there.
-/

public section

open Filter Topology

namespace Real

/-- A positive power of `1 - x` vanishes as `x → 1`. -/
theorem tendsto_one_sub_rpow_nhds_one {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => (1 - x) ^ β) (𝓝 1) (𝓝 0) :=
  ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (sub_self 1)).rpow_const_nhds_zero hβ

end Real
