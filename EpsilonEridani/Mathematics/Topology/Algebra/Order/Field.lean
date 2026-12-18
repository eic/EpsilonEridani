/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.Order.Field

/-!
# Limits of division in ordered fields

A positive constant divided by a variable tending to zero from the right tends to positive
infinity. In regulated integrals this lets an upper endpoint expressed as a positive fixed
cutoff divided by the regulator tend to infinity as the regulator tends to zero.
-/

public section

namespace EpsilonEridani

open Filter
open scoped Topology

/-- Dividing a positive constant by a variable tending to zero from the right gives a limit of
positive infinity. -/
theorem tendsto_const_div_nhdsGT_zero_atTop {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {c : 𝕜} (hc : 0 < c) :
    Tendsto (fun x : 𝕜 => c / x) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc

end EpsilonEridani
