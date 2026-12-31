/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.EventShape.CParameter.Tensor
public import EpsilonEridani.QFT.Jets.Frame.Witness

/-!
# Examples of event shapes

The `C` parameter of three final states of massless momenta in the rest frame
`Frame.Witness.restFrameFour` of the `+---` Minkowski form, where spatial norms and opening angles
are the Euclidean ones of the last three components.

* Two back-to-back momenta, a two-jet configuration, have `C = 0`
  (`cParameter_restFrameFour_backToBack`).
* The symmetric three-jet ("Mercedes") configuration of three momenta of equal energy in a plane
  at opening angles `2π / 3`, balanced in spatial momentum, has `C = 3 / 4`
  (`cParameter_restFrameFour_mercedes`).
* Three momenta of equal energy along the three orthogonal spatial axes have `C = 1`
  (`cParameter_restFrameFour_orthogonal`). In three spatial dimensions this is the largest value
  of `C` (`cParameter_restFrameFour_le_one`).

## References

* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §3.3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets
namespace Frame
namespace Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gFour_isSymm)

/-- Two back-to-back massless momenta, the two-jet configuration, have `C = 0`. -/
theorem cParameter_restFrameFour_backToBack :
    restFrameFour.cParameter {![1, 1, 0, 0], ![1, -1, 0, 0]} = 0 := by
  rw [cParameter_pair _ (gFour_isSymm.restrict _)]
  simp [cParameterWeight_def, spatialNorm_restFrameFour_apply, cosAngle_restFrameFour_apply]

/-- The symmetric three-jet ("Mercedes") configuration of three massless momenta of equal energy
at mutual opening angles `2π / 3` in a plane has `C = 3 / 4`. -/
theorem cParameter_restFrameFour_mercedes :
    restFrameFour.cParameter {![1, 1, 0, 0], ![1, -1 / 2, √3 / 2, 0], ![1, -1 / 2, -(√3 / 2), 0]} =
      3 / 4 := by
  have h3 : √3 / 2 * (√3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [cParameter_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, cParameterWeight_def,
    spatialNorm_restFrameFour_apply, cosAngle_restFrameFour_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, neg_div,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), even_two, Even.neg_pow]
  norm_num [h3]

/-- Three massless momenta of equal energy along the three orthogonal spatial axes have `C = 1`. -/
theorem cParameter_restFrameFour_orthogonal :
    restFrameFour.cParameter {![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]} = 1 := by
  rw [cParameter_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, cParameterWeight_def,
    spatialNorm_restFrameFour_apply, cosAngle_restFrameFour_apply]
  norm_num

/-- Every final state has `C ≤ 1` in the rest frame of the `+---` Minkowski form, the value attained
by three massless momenta of equal energy along orthogonal axes. -/
theorem cParameter_restFrameFour_le_one (s : Multiset (Fin 4 → ℝ)) :
    restFrameFour.cParameter s ≤ 1 :=
  cParameter_le_one (gFour_isSymm.restrict _) apply_spatialPart_self_restFrameFour_nonpos
    (by simp) s

end Witness
end Frame
end Jets
end QFT
end EpsilonEridani
