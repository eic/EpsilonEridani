/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
import EpsilonEridani.Mathematics.Topology.Algebra.Module.LocalFactorizationExtensions

/-!
# A lower bound on the order of a meromorphic function

Mathlib characterises the functions of order exactly `n` at a point by a factorisation
`(z - x) ^ n • g z` with `g` analytic and nonvanishing, and those of nonnegative order by an
analytic extension. This file states the version for an arbitrary lower bound `k` on the order,
where `g` may vanish, and deduces that a continuous linear map does not lower the order.

## Main statements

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

/-- A continuous linear map sends a function meromorphic at `x` to a function meromorphic at `x`,
without lowering its order. Both conclusions follow from one transport of the analytic
factorization of `f`. -/
private theorem meromorphicAt_and_le_meromorphicOrderAt_comp (L : E →L[𝕜] E')
    (hf : MeromorphicAt f x) : MeromorphicAt (fun z ↦ L (f z)) x ∧
      meromorphicOrderAt f x ≤ meromorphicOrderAt (fun z ↦ L (f z)) x := by
  cases h : meromorphicOrderAt f x with
  | top =>
    have hL0 : ∀ᶠ z in 𝓝[≠] x, L (f z) = 0 :=
      (meromorphicOrderAt_eq_top_iff.1 h).mono fun z hz ↦ by simp [hz]
    refine ⟨(MeromorphicAt.const 0 x).congr ?_,
      top_le_iff.2 (meromorphicOrderAt_eq_top_iff.2 hL0)⟩
    filter_upwards [hL0] with z hz using hz.symm
  | coe k =>
    obtain ⟨g, hg, hfg⟩ :=
      EpsilonEridani.meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt.1 ⟨hf, h.ge⟩
    have hLfg : (fun z ↦ L (f z)) =ᶠ[𝓝[≠] x] fun z ↦ (z - x) ^ k • L (g z) := by
      filter_upwards [hfg] with z hz using by simp [hz]
    exact EpsilonEridani.meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt.2
      ⟨fun z ↦ L (g z), (L.analyticAt _).comp hg, hLfg⟩

/-- A continuous linear map sends a function meromorphic at `x` to a function meromorphic at `x`. -/
theorem meromorphicAt_comp (L : E →L[𝕜] E') (hf : MeromorphicAt f x) :
    MeromorphicAt (fun z ↦ L (f z)) x :=
  (meromorphicAt_and_le_meromorphicOrderAt_comp L hf).1

/-- A continuous linear map does not lower the order of a function meromorphic at `x`. -/
theorem le_meromorphicOrderAt_comp (L : E →L[𝕜] E') (hf : MeromorphicAt f x) :
    meromorphicOrderAt f x ≤ meromorphicOrderAt (fun z ↦ L (f z)) x :=
  (meromorphicAt_and_le_meromorphicOrderAt_comp L hf).2

end ContinuousLinearMap
