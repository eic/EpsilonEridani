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
where `g` may vanish.

## Main statement

* `EpsilonEridani.meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt`: `f` is
  meromorphic at `x` of order at least `k` if and only if it is `(z - x) ^ k • g z` near `x`, off
  `x`, with `g` analytic at `x`.
-/

public section

open Filter Topology

namespace EpsilonEridani

/-- A function is meromorphic at `x` of order at least `k` if and only if it agrees on a punctured
neighbourhood of `x` with `(z - x) ^ k • g z` for a function `g` analytic at `x`. -/
theorem meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    {k : ℤ} : MeromorphicAt f x ∧ (k : WithTop ℤ) ≤ meromorphicOrderAt f x ↔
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
    refine ⟨g, hg, ?_⟩
    filter_upwards [hfg, self_mem_nhdsWithin] with z hz (hzx : z ≠ x)
    rwa [zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero k (sub_ne_zero.2 hzx))] at hz
  · rw [meromorphicOrderAt_congr hfg, fun_meromorphicOrderAt_smul (hpow k) hg.meromorphicAt,
      fun_meromorphicOrderAt_zpow_id_sub_const]
    exact le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg

end EpsilonEridani
