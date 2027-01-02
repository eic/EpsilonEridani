/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Order.Field

/-!
# Quotient limits at a vanishing denominator

A quotient with a positive numerator limit and a power-law denominator diverges to positive
infinity at the endpoint. The limit uses `TauCeti.tendsto_inv_pow_sub_nhdsLT_iff`.
-/

public section

open Filter
open scoped Topology

/-- A quotient with positive numerator limit and denominator `c * (a - x)^n`, where
`c > 0` and `n ≠ 0`, tends to positive infinity as `x` approaches `a` from below. -/
theorem Filter.Tendsto.div_const_mul_sub_pow_nhdsLT_atTop
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {p : 𝕜 → 𝕜} {a L c : 𝕜} {n : ℕ}
    (hp : Tendsto p (𝓝[<] a) (𝓝 L)) (hL : 0 < L) (hc : 0 < c) (hn : n ≠ 0) :
    Tendsto (fun x => p x / (c * (a - x) ^ n)) (𝓝[<] a) atTop :=
  ((hp.div_const c).pos_mul_atTop (div_pos hL hc)
    ((TauCeti.tendsto_inv_pow_sub_nhdsLT_iff (a := a)).2 hn)).congr fun x => by
      rw [← div_eq_mul_inv, div_div]
