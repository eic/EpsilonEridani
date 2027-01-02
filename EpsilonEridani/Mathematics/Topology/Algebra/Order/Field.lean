/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.Algebra.Order.Field

/-!
# Limits of division and multiplication in ordered fields

A positive constant divided by a variable tending to zero from the right tends to positive
infinity. In regulated integrals this lets an upper endpoint expressed as a positive fixed
cutoff divided by the regulator tend to infinity as the regulator tends to zero.
For the reciprocal power criterion as `x` approaches `a` from below, see
`TauCeti.tendsto_inv_pow_sub_nhdsLT_iff`.

A neighbourhood of a point `x` contains the start `x, x r, …, x r ^ N` of a geometric progression
of any given length, for some ratio `0 < r < 1` (`exists_mem_Ioo_forall_mul_pow_mem`).
-/

public section

open Filter
open scoped Topology

/-- A quotient tends to positive infinity when the numerator tends to a positive limit
and the denominator tends to zero from above. -/
theorem Filter.Tendsto.div_nhdsGT_zero_atTop_of_pos {α 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter α}
    {p d : α → 𝕜} {L : 𝕜} (hp : Tendsto p l (𝓝 L)) (hL : 0 < L)
    (hd : Tendsto d l (𝓝[>] 0)) :
    Tendsto (fun x => p x / d x) l atTop := by
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hp.pos_mul_atTop hL hd.inv_tendsto_nhdsGT_zero

/-- A positive multiple of a nonzero power of `a - x` tends to zero from above as `x`
approaches `a` from below. -/
theorem EpsilonEridani.tendsto_mul_sub_pow_nhdsLT_nhdsGT_zero
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {a c : 𝕜} {n : ℕ} (hc : 0 < c) (hn : n ≠ 0) :
    Tendsto (fun x => c * (a - x) ^ n) (𝓝[<] a) (𝓝[>] 0) := by
  have hinv := (TauCeti.tendsto_inv_pow_sub_nhdsLT_iff (a := a) (k := n)).2 hn
  simpa only [Function.comp_def, mul_inv, inv_inv] using
    tendsto_inv_atTop_nhdsGT_zero.comp (hinv.const_mul_atTop (inv_pos.2 hc))

/-- A quotient with positive numerator limit and denominator `c * (a - x)^n`, where
`c > 0` and `n ≠ 0`, tends to positive infinity as `x` approaches `a` from below. -/
theorem Filter.Tendsto.div_mul_sub_pow_nhdsLT_atTop
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {p : 𝕜 → 𝕜} {a L c : 𝕜} {n : ℕ}
    (hp : Tendsto p (𝓝[<] a) (𝓝 L)) (hL : 0 < L) (hc : 0 < c) (hn : n ≠ 0) :
    Tendsto (fun x => p x / (c * (a - x) ^ n)) (𝓝[<] a) atTop :=
  hp.div_nhdsGT_zero_atTop_of_pos hL (EpsilonEridani.tendsto_mul_sub_pow_nhdsLT_nhdsGT_zero hc hn)

namespace EpsilonEridani

/-- Dividing a positive constant by a variable tending to zero from the right gives a limit of
positive infinity. -/
theorem tendsto_const_div_nhdsGT_zero_atTop {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {c : 𝕜} (hc : 0 < c) :
    Tendsto (fun x : 𝕜 => c / x) (𝓝[>] 0) atTop :=
  tendsto_const_nhds.div_nhdsGT_zero_atTop_of_pos hc tendsto_id

/-- Every neighbourhood `s` of `x` contains the points `x * r ^ n` with `n ≤ N`, for some ratio `r`
strictly between zero and one. -/
theorem exists_mem_Ioo_forall_mul_pow_mem {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {x : 𝕜} {s : Set 𝕜}
    (hs : s ∈ 𝓝 x) (N : ℕ) : ∃ r ∈ Set.Ioo (0 : 𝕜) 1, ∀ n ≤ N, x * r ^ n ∈ s := by
  have h : ∀ᶠ r in 𝓝[<] (1 : 𝕜), ∀ n ∈ Set.Iic N, x * r ^ n ∈ s := by
    refine (Filter.eventually_all_finite (Set.finite_Iic N)).2 fun n _ => ?_
    have hcont : ContinuousAt (fun r : 𝕜 => x * r ^ n) 1 := by fun_prop
    exact (hcont.mono_left nhdsWithin_le_nhds).eventually_mem (by simpa using hs)
  obtain ⟨r, hr, hr'⟩ := (h.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨r, hr', hr⟩

end EpsilonEridani
