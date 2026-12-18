/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Limits and asymptotics of reciprocals

A shifted reciprocal `1/(x + a)` is asymptotically equivalent to `1/x` as `x → ∞`, so it is
`O(1/x)`. Closed-form moments of splitting kernels are sums of such terms beside the harmonic
sums, and this bounds them. A positive constant divided by a variable tending to zero from
the right tends to positive infinity.

## Main results

* `EpsilonEridani.isBigO_add_inv_inv`: `1/(x + a) = O(1/x)` as `x → ∞` for every real shift `a`.
* `EpsilonEridani.isBigO_natCast_add_inv_inv`: the same along the natural numbers.
* `EpsilonEridani.tendsto_div_nhdsGT_zero_atTop`: a positive constant over a denominator
  tending to zero from the right diverges to positive infinity.
-/

public section

namespace EpsilonEridani

open Filter Asymptotics
open scoped Topology

/-- **A shifted reciprocal decays like the reciprocal**: `1/(x + a) = O(1/x)` as `x → ∞`, for
every real shift `a`. -/
theorem isBigO_add_inv_inv (a : ℝ) :
    (fun x : ℝ => (x + a)⁻¹) =O[atTop] (fun x : ℝ => x⁻¹) := by
  -- `x + a ~ x` because `|x| → ∞`; inverting preserves `~`, and `~` implies `O`.
  have h : (fun x : ℝ => x + a) ~[atTop] fun x : ℝ => x :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop (by
      simpa only [Function.comp_def] using tendsto_norm_atTop_atTop)
  simpa only [Pi.inv_def] using h.inv.isBigO

/-- **A shifted reciprocal decays like the reciprocal** along the natural numbers:
`1/(N + a) = O(1/N)` as `N → ∞`, for every real shift `a`. -/
theorem isBigO_natCast_add_inv_inv (a : ℝ) :
    (fun n : ℕ => ((n : ℝ) + a)⁻¹) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) :=
  (isBigO_add_inv_inv a).natCast_atTop

/-- Dividing a positive constant by a variable tending to zero from the right gives a limit of
positive infinity. -/
theorem tendsto_div_nhdsGT_zero_atTop {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {c : 𝕜} (hc : 0 < c) :
    Tendsto (fun x : 𝕜 => c / x) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc

end EpsilonEridani
