/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration over Euclidean three-space, plane by plane

TauCeti's `TauCeti.measurePreserving_euclideanSpaceEquivProd` splits one coordinate off
`EuclideanSpace ℝ (Fin (n + 1))`. In three dimensions, with the third coordinate split off and the
other two written as a point of `ℝ × ℝ`, it expresses an integral over space as an iterated integral
over the planes orthogonal to the third axis, where plane coordinates such as Mathlib's
`polarCoord` apply.

## Main statements

* `EpsilonEridani.lintegral_euclideanSpace_fin_three`: Tonelli's theorem over the planes orthogonal
  to the third axis.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal

/-- Lebesgue measure on Euclidean three-space as an iterated integral, first over the plane of the
first two coordinates and then over the third coordinate. -/
theorem lintegral_euclideanSpace_fin_three {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hf : AEMeasurable f) : ∫⁻ x, f x = ∫⁻ w : ℝ, ∫⁻ q : ℝ × ℝ, f !₂[q.1, q.2, w] := by
  have he := (TauCeti.measurePreserving_euclideanSpaceEquivProd (2 : Fin 3)).symm
  have he₂ := (volume_preserving_finTwoArrow ℝ).symm
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod (fun y => f ((TauCeti.euclideanSpaceEquivProd 2).symm y))
    (hf.comp_quasiMeasurePreserving he.quasiMeasurePreserving)).trans (lintegral_congr fun w => ?_)
  rw [← he₂.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun q => congrArg f ?_
  rw [TauCeti.euclideanSpaceEquivProd_symm_apply]
  ext i
  rcases Fin.eq_self_or_eq_succAbove 2 i with rfl | ⟨j, rfl⟩
  · simp
  · rw [PiLp.toLp_apply, Fin.insertNth_apply_succAbove]
    fin_cases j <;> simp [MeasurableEquiv.finTwoArrow, Fin.succAbove]

end EpsilonEridani
