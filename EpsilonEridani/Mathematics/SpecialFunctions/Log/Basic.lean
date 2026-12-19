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
`log (x / a) → ∞` as `x → ∞` for every `a ≠ 0` (`tendsto_log_div_const_atTop`), the logarithm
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

/-- For `a ≠ 0`, `log (x / a) → ∞` as `x → ∞`: for `a < 0` the quotient tends to `-∞`, and
`log` is even. -/
theorem tendsto_log_div_const_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun x : ℝ ↦ log (x / a)) atTop atTop := by
  rcases ha.lt_or_gt with ha | ha
  · simpa only [Function.comp_def, id_eq, log_neg_eq_log] using tendsto_log_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.atTop_div_const_of_neg ha))
  · exact tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)

end EpsilonEridani
