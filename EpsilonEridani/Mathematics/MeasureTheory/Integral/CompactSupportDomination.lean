/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Local domination from common compact support

Joint continuity on a common compact support yields a local integrable bound for a family of
functions. This provides a domination hypothesis for parameter-dependent integrals.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace EpsilonEridani

/-- A jointly continuous family on `s ×ˢ K` which vanishes off the compact set `K` for parameters
near `a` within `s` has a common integrable norm bound there, for any measure finite on compact
sets. The bound holds at every point of the integration space. -/
theorem exists_integrable_bound_of_compact_support
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SeminormedAddCommGroup E]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {f : X → Y → E}
    {s : Set X} {a : X} {K : Set Y} (ha : a ∈ s) (hK : IsCompact K)
    (hf : ContinuousOn f.uncurry (s ×ˢ K))
    (hzero : ∀ᶠ b in 𝓝[s] a, ∀ z ∉ K, f b z = 0) :
    ∃ bound : Y → ℝ, Integrable bound μ ∧ ∀ᶠ b in 𝓝[s] a, ∀ z, ‖f b z‖ ≤ bound z := by
  have hSlice : ContinuousOn (f a) K :=
    hf.comp (Continuous.prodMk_right a).continuousOn (fun _ hz => ⟨ha, hz⟩)
  obtain ⟨U, hU, hClose⟩ := hK.mem_uniformity_of_prod hf ha
    (Metric.dist_mem_uniformity (zero_lt_one : (0 : ℝ) < 1))
  refine ⟨K.indicator (fun z => ‖f a z‖ + 1), ?_, ?_⟩
  · exact ((hSlice.norm.add continuousOn_const).integrableOn_compact hK).integrable_indicator
      hK.measurableSet
  · filter_upwards [hU, hzero] with b hb hz
    intro z
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      have hdist : dist (f b z) (f a z) < 1 := hClose b hb z hzK
      rw [dist_eq_norm] at hdist
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right hdist.le _)
    · simp [indicator_of_notMem hzK, hz z hzK]

end EpsilonEridani
