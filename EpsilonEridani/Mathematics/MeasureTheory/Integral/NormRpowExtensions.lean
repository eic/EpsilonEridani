/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integrability of a translated norm power outside a ball

Tau Ceti's `TauCeti.integrableOn_norm_rpow_compl_closedBall_iff` decides integrability of
`z ↦ ‖z‖ ^ s` outside a closed ball centred at the origin. This file transports it to a closed
ball centred at an arbitrary point `x`, mirroring the translation
`TauCeti.integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball` for balls.

## Main statements

* `TauCeti.integrableOn_norm_sub_rpow_compl_closedBall_iff_integrableOn_norm_rpow_compl_closedBall`:
  translation invariance outside a closed ball.
* `TauCeti.integrableOn_norm_sub_rpow_compl_closedBall_iff`: `y ↦ ‖x - y‖ ^ s` is integrable
  outside a positive-radius closed ball about `x` exactly when `s < -dim E`.
-/

public section

open MeasureTheory Metric Set

namespace TauCeti

/-- Translation invariance reducing integrability of `y ↦ ‖x - y‖ ^ s` outside `closedBall x R`
to integrability of `z ↦ ‖z‖ ^ s` outside `closedBall 0 R`. -/
theorem integrableOn_norm_sub_rpow_compl_closedBall_iff_integrableOn_norm_rpow_compl_closedBall
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E}
    [μ.IsAddLeftInvariant] {s R : ℝ} (x : E) :
    IntegrableOn (fun y : E => ‖x - y‖ ^ s) (closedBall x R)ᶜ μ ↔
      IntegrableOn (fun z : E => ‖z‖ ^ s) (closedBall 0 R)ᶜ μ := by
  have hpre : (fun z : E => x + z) ⁻¹' (closedBall x R)ᶜ = (closedBall (0 : E) R)ᶜ := by
    ext z; simp [mem_closedBall]
  rw [← (measurePreserving_add_left μ x).integrableOn_comp_preimage
    (measurableEmbedding_addLeft x), hpre]
  simp only [Function.comp_def, sub_add_cancel_left, norm_neg]

/-- The kernel `y ↦ ‖x - y‖ ^ s` is integrable outside a positive-radius closed ball about `x`
exactly below the negative dimension. -/
theorem integrableOn_norm_sub_rpow_compl_closedBall_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s R : ℝ} (hR : 0 < R) (x : E) :
    IntegrableOn (fun y : E => ‖x - y‖ ^ s) (closedBall x R)ᶜ μ ↔
      s < -(Module.finrank ℝ E : ℝ) := by
  rw [integrableOn_norm_sub_rpow_compl_closedBall_iff_integrableOn_norm_rpow_compl_closedBall,
    integrableOn_norm_rpow_compl_closedBall_iff hR]

end TauCeti
