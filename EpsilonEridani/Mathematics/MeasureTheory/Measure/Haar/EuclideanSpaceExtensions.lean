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
  let e := (TauCeti.euclideanSpaceEquivProd (2 : Fin 3)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (TauCeti.measurePreserving_euclideanSpaceEquivProd 2)
  have hsymm (y : ℝ × ℝ × ℝ) : e.symm y = !₂[y.2.1, y.2.2, y.1] := by
    rw [MeasurableEquiv.symm_apply_eq, MeasurableEquiv.trans_apply,
      TauCeti.euclideanSpaceEquivProd_apply]
    rfl
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  refine (lintegral_prod (fun y => f (e.symm y))
    (hf.comp_quasiMeasurePreserving he.symm.quasiMeasurePreserving)).trans ?_
  simp only [hsymm]

end EpsilonEridani
