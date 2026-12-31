/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Topology.MetricSpace.EBall

/-!
# Spheres in a punctured ball

## Main statement

* `EpsilonEridani.exists_sphere_subset_eball_sdiff_singleton`: a punctured ball of positive radius
  contains a sphere of positive radius about its centre.
-/

public section

open Metric TauCeti
open scoped ENNReal

namespace EpsilonEridani

/-- If `r > 0`, then the punctured ball of radius `r` about `a` contains the sphere about `a` of
some radius `0 < ρ < r`. -/
theorem exists_sphere_subset_eball_sdiff_singleton {X : Type*} [PseudoMetricSpace X] (a : X)
    {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < r ∧ sphere a ρ ⊆ eball a r \ {a} := by
  obtain ⟨ρ, -, hρ, hρr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 hρ
  exact ⟨ρ, hρ0, hρr, (sphere_subset_eball_sdiff_closedBall hρ0 hρr).trans
    (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.2 (mem_closedBall_self le_rfl)))⟩

end EpsilonEridani
