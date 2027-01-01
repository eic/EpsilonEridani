/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LocalFactorization

/-!
# Moving the power in a local factorization

Tau Ceti's `TauCeti.Topology.Algebra.Module.LocalFactorization` treats local factorizations
`(z - x) ^ k • g z` off a point `x`, with an integral exponent `k`. This file adds that the power
can be moved to the other side of the equation.

## Main statement

* `EpsilonEridani.eventuallyEq_sub_zpow_smul_iff`: near `x`, off `x`, the factorization
  `f z = (z - x) ^ k • g z` is equivalent to `(z - x) ^ (-k) • f z = g z`.
-/

public section

open Filter Topology

namespace EpsilonEridani

/-- On a punctured neighbourhood of `x`, a factor `(z - x) ^ k` can be moved to the other side of an
equation as `(z - x) ^ (-k)`. -/
theorem eventuallyEq_sub_zpow_smul_iff {𝕜 E : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [MulAction 𝕜 E] {f g : 𝕜 → E} {x : 𝕜} {k : ℤ} :
    f =ᶠ[𝓝[≠] x] (fun z ↦ (z - x) ^ k • g z) ↔ (fun z ↦ (z - x) ^ (-k) • f z) =ᶠ[𝓝[≠] x] g := by
  refine eventually_congr (eventually_mem_nhdsWithin.mono fun z (hz : z ≠ x) ↦ ?_)
  simp only [zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero k (sub_ne_zero.2 hz))]

end EpsilonEridani
