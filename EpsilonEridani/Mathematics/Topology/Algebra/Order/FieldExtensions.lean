/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field

/-!
# Quotient limits at a vanishing denominator

A quotient diverges to positive infinity when its numerator has a positive limit
and its denominator tends to zero from above. For the reciprocal power criterion
as `x` approaches `a` from below, see `TauCeti.tendsto_inv_pow_sub_nhdsLT_iff`.
-/

public section

open Filter
open scoped Topology

/-- A quotient tends to positive infinity when the numerator tends to a positive limit
and the denominator tends to zero from above. -/
theorem Filter.Tendsto.div_atTop_of_pos_of_tendsto_nhdsGT_zero
    {α 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter α}
    {p d : α → 𝕜} {L : 𝕜} (hp : Tendsto p l (𝓝 L)) (hL : 0 < L)
    (hd : Tendsto d l (𝓝[>] 0)) :
    Tendsto (fun x => p x / d x) l atTop := by
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hp.pos_mul_atTop hL hd.inv_tendsto_nhdsGT_zero

/-- A positive multiple of a nonzero power of `a - x` tends to zero from above as `x`
approaches `a` from below. -/
theorem EpsilonEridani.tendsto_mul_sub_pow_nhdsLT_nhdsGT_zero
    {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {a c : R} {n : ℕ} (hc : 0 < c) (hn : n ≠ 0) :
    Tendsto (fun x => c * (a - x) ^ n) (𝓝[<] a) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hcont : Continuous fun x => c * (a - x) ^ n := by fun_prop
    exact (hcont.tendsto' a 0 (by rw [sub_self, zero_pow hn, mul_zero])).mono_left
      nhdsWithin_le_nhds
  · exact mem_of_superset self_mem_nhdsWithin fun x hx => mul_pos hc (pow_pos (sub_pos.2 hx) n)

/-- A quotient with positive numerator limit and denominator `c * (a - x)^n`, where
`c > 0` and `n ≠ 0`, tends to positive infinity as `x` approaches `a` from below. -/
theorem Filter.Tendsto.div_mul_sub_pow_nhdsLT_atTop
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {p : 𝕜 → 𝕜} {a L c : 𝕜} {n : ℕ}
    (hp : Tendsto p (𝓝[<] a) (𝓝 L)) (hL : 0 < L) (hc : 0 < c) (hn : n ≠ 0) :
    Tendsto (fun x => p x / (c * (a - x) ^ n)) (𝓝[<] a) atTop :=
  hp.div_atTop_of_pos_of_tendsto_nhdsGT_zero hL
    (EpsilonEridani.tendsto_mul_sub_pow_nhdsLT_nhdsGT_zero hc hn)
