/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order

/-!
# A lower bound on the order of a meromorphic function

Mathlib characterises the functions of order exactly `n` at a point by a factorisation
`(z - x) ^ n • g z` with `g` analytic and nonvanishing, and those of nonnegative order by an
analytic extension. This file states the version for an arbitrary lower bound `k` on the order,
where `g` may vanish, and deduces that a continuous linear map does not lower the order.

## Main statements

* `EpsilonEridani.eventuallyEq_sub_zpow_smul_iff`: near `x`, off `x`, the factorisation
  `f z = (z - x) ^ k • g z` is equivalent to `(z - x) ^ (-k) • f z = g z`.
* `EpsilonEridani.meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt`: `f` is
  meromorphic at `x` of order at least `k` if and only if it is `(z - x) ^ k • g z` near `x`, off
  `x`, with `g` analytic at `x`.
* `ContinuousLinearMap.meromorphicAt_comp` and `ContinuousLinearMap.le_meromorphicOrderAt_comp`: a
  continuous linear map preserves meromorphy and does not lower the order.
-/

public section

open Filter Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {x : 𝕜}

namespace EpsilonEridani

/-- On a punctured neighbourhood of `x`, a factor `(z - x) ^ k` can be moved to the other side of an
equation as `(z - x) ^ (-k)`. -/
theorem eventuallyEq_sub_zpow_smul_iff {g : 𝕜 → E} {k : ℤ} :
    f =ᶠ[𝓝[≠] x] (fun z ↦ (z - x) ^ k • g z) ↔ (fun z ↦ (z - x) ^ (-k) • f z) =ᶠ[𝓝[≠] x] g := by
  refine eventually_congr (eventually_mem_nhdsWithin.mono fun z (hz : z ≠ x) ↦ ?_)
  simp only [zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero k (sub_ne_zero.2 hz))]

/-- A function is meromorphic at `x` of order at least `k` if and only if it agrees on a punctured
neighbourhood of `x` with `(z - x) ^ k • g z` for a function `g` analytic at `x`. -/
theorem meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt {k : ℤ} :
    MeromorphicAt f x ∧ (k : WithTop ℤ) ≤ meromorphicOrderAt f x ↔
      ∃ g : 𝕜 → E, AnalyticAt 𝕜 g x ∧ f =ᶠ[𝓝[≠] x] fun z ↦ (z - x) ^ k • g z := by
  have hpow (j : ℤ) : MeromorphicAt (fun z : 𝕜 ↦ (z - x) ^ j) x := by fun_prop
  refine ⟨fun ⟨hm, hk⟩ ↦ ?_, fun ⟨g, hg, hfg⟩ ↦
    ⟨((hpow k).fun_smul hg.meromorphicAt).congr hfg.symm, ?_⟩⟩
  · -- `(z - x) ^ (-k) • f z` has nonnegative order, so it extends analytically across `x`.
    have hord : 0 ≤ meromorphicOrderAt (fun z ↦ (z - x) ^ (-k) • f z) x := by
      rw [fun_meromorphicOrderAt_smul (hpow _) hm, fun_meromorphicOrderAt_zpow_id_sub_const]
      calc (0 : WithTop ℤ) = ((-k : ℤ) : WithTop ℤ) + (k : WithTop ℤ) := by
            rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
        _ ≤ _ := by gcongr
    obtain ⟨g, hg, hfg⟩ := ((hpow _).fun_smul hm).meromorphicOrderAt_nonneg_iff.1 hord
    exact ⟨g, hg, eventuallyEq_sub_zpow_smul_iff.2 hfg⟩
  · rw [meromorphicOrderAt_congr hfg, fun_meromorphicOrderAt_smul (hpow k) hg.meromorphicAt,
      fun_meromorphicOrderAt_zpow_id_sub_const]
    exact le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg

end EpsilonEridani

namespace ContinuousLinearMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

/-- A continuous linear map sends a function meromorphic at `x` to a function meromorphic at `x`. -/
theorem meromorphicAt_comp (L : E →L[𝕜] E') (hf : MeromorphicAt f x) :
    MeromorphicAt (fun z ↦ L (f z)) x := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by simpa only [Function.comp_def, map_smul] using (L.analyticAt _).comp hn⟩

/-- A continuous linear map does not lower the order of a function meromorphic at `x`. -/
theorem le_meromorphicOrderAt_comp (L : E →L[𝕜] E') (hf : MeromorphicAt f x) :
    meromorphicOrderAt f x ≤ meromorphicOrderAt (fun z ↦ L (f z)) x := by
  cases h : meromorphicOrderAt f x with
  | top =>
    rw [top_le_iff, meromorphicOrderAt_eq_top_iff]
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h] with z hz using by rw [hz, map_zero]
  | coe k =>
    obtain ⟨g, hg, hfg⟩ :=
      EpsilonEridani.meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt.1 ⟨hf, h.ge⟩
    exact (EpsilonEridani.meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt.2
      ⟨fun z ↦ L (g z), (L.analyticAt _).comp hg,
        hfg.mono fun z hz ↦ by simp only [hz, map_smul]⟩).2

end ContinuousLinearMap
