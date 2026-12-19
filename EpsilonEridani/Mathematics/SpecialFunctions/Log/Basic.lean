/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithmic divergences at the origin and at infinity

`-log x → ∞` as `x → 0⁺` (`tendsto_neg_log_nhdsGT_zero`), the divergence that logarithmic
small-argument estimates compare against, such as those for the modified Bessel function `K₀`
(`EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic`). At the other end,
`log (x / a) → ∞` as `x → ∞` for every `0 < a` (`tendsto_log_div_const_atTop`), the logarithm
of a large scale measured in units of a fixed one, such as the hard scale over a hadronic scale
in `EpsilonEridani.QFT.Factorization.Theorems.Framework.PowerSuppressed`.
-/

public section

open Real Filter Topology

namespace EpsilonEridani

/-- `-log x → ∞` as `x → 0⁺`, the divergence that every logarithmic small-argument estimate
compares against. -/
theorem tendsto_neg_log_nhdsGT_zero : Tendsto (fun x : ℝ ↦ -log x) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

/-- For `0 < a`, `log (x / a) → ∞` as `x → ∞`. -/
theorem tendsto_log_div_const_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ log (x / a)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)

end EpsilonEridani
