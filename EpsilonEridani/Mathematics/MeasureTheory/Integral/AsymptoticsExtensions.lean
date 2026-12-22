/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Integrability and asymptotics of integrals

A locally integrable function `f` on a proper normed group whose `k`-th norm moment
`x ↦ ‖x‖ ^ k • f x` is integrable is itself integrable
(`MeasureTheory.LocallyIntegrable.integrable_of_integrable_norm_pow_smul`). It is the special case
of Mathlib's `MeasureTheory.LocallyIntegrable.integrable_of_isBigO_cocompact` with comparison
function the moment itself: outside the closed unit ball `‖f x‖ ≤ ‖x‖ ^ k * ‖f x‖`.

Asymptotic equivalence also passes to tail integrals when the comparison function is eventually
nonnegative and both functions are integrable on sufficiently far tails.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [SeminormedAddCommGroup α] [ProperSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E}

/-- A locally integrable function whose `k`-th norm moment `x ↦ ‖x‖ ^ k • f x` is integrable is
integrable. -/
theorem LocallyIntegrable.integrable_of_integrable_norm_pow_smul (hf : LocallyIntegrable f μ)
    (k : ℕ) (hmom : Integrable (fun x => ‖x‖ ^ k • f x) μ) : Integrable f μ := by
  refine hf.integrable_of_isBigO_cocompact (Asymptotics.IsBigO.of_bound 1 ?_)
    (hmom.integrableAtFilter _)
  -- Outside the closed unit ball `‖f x‖ ≤ ‖x‖ ^ k * ‖f x‖`.
  filter_upwards [(isCompact_closedBall (0 : α) 1).compl_mem_cocompact] with x hx
  have hx : 1 ≤ ‖x‖ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  rw [one_mul, norm_smul, norm_pow, norm_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hx)

end MeasureTheory

namespace EpsilonEridani

open Asymptotics Filter MeasureTheory Set

/-- Asymptotically equivalent real functions have asymptotically equivalent tail integrals
when the comparison function is eventually nonnegative and both are integrable on sufficiently
far tails. -/
theorem isEquivalent_integral_Ioi_of_nonneg (f g : ℝ → ℝ) {μ : Measure ℝ}
    (h : f ~[atTop] g) (hg₀ : ∀ᶠ x in atTop, 0 ≤ g x)
    (hf : ∀ᶠ x in atTop, IntegrableOn f (Ioi x) μ)
    (hg : ∀ᶠ x in atTop, IntegrableOn g (Ioi x) μ) :
    (fun x ↦ ∫ t in Ioi x, f t ∂μ) ~[atTop] fun x ↦ ∫ t in Ioi x, g t ∂μ := by
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((h.isLittleO.bound hε).and hg₀)
  filter_upwards [eventually_ge_atTop R, hf, hg] with x hx hfx hgx
  have hnonneg : ∀ t ∈ Ioi x, 0 ≤ g t := fun t ht ↦ (hR t (hx.trans ht.le)).2
  simp only [Pi.sub_apply, ← integral_sub hfx hgx,
    Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi hnonneg), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hgx.const_mul ε) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Pi.sub_apply, Real.norm_of_nonneg (hnonneg t ht)] using
    (hR t (hx.trans ht.le)).1

end EpsilonEridani
