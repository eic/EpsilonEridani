/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Basic

/-!
# The volume of a closed ball in `Space`

Extensions to `Physlib.SpaceAndTime.Space.Integrals.Basic`, which evaluates the volume of the
unit ball of `Space`. Scaling it, the closed ball of radius `R ≥ 0` about any point of `Space`
has volume `4/3 π R³`.

## Main statements

* `Space.volume_real_closedBall_three`: `volume.real (closedBall x R) = 4 / 3 * π * R ^ 3`.
-/

public section

open MeasureTheory Metric Real

namespace Space

/-- The closed ball of radius `R ≥ 0` about any point of `Space` has volume `4/3 π R³`. -/
lemma volume_real_closedBall_three (x : Space) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall x R) = 4 / 3 * π * R ^ 3 := by
  simp [Measure.addHaar_real_closedBall _ _ hR, finrank_eq_dim, volume_metricBall_three_real]
  ring

end Space
