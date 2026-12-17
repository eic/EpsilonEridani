/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Virtual photon momentum in DIS

In the target rest frame, Bjorken `x` and the virtuality `Q²` determine the photon energy.
When the photon has zero transverse momentum and points along the positive third axis,
its energy and virtuality determine its longitudinal momentum.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics

open Lorentz.Vector EpsilonEridani.LightFront
open scoped Real

local notation "V" => Lorentz.Vector 3
local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- At fixed Bjorken `x` and virtuality `Q²`, the photon energy in the target rest frame
is `ν = Q² / (2 M x)`. -/
lemma timeComponent_q_eq_Q2_div (K : DisKinematics V) (hp : K.p.spatialPart = 0)
    (hx : K.xBj η ≠ 0) :
    K.q.timeComponent = K.Q2 η / (2 * K.p.timeComponent * K.xBj η) := by
  have hpq := K.pq_ne_zero_of_xBj_ne_zero η hx
  have h := K.two_xBj_mul_pq η hpq
  rw [ContinuousLinearMap.toBilinForm_apply,
    minkowskiProduct_eq_timeComponent_mul_of_spatialPart_eq_zero _ _ hp] at hpq h
  have hM := (mul_ne_zero_iff.mp hpq).1
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hM) hx)).2
  linear_combination h

/-- For a photon directed along the positive third axis, its longitudinal momentum is
`√(ν² + Q²)`, where `ν` is its energy. -/
lemma q_inr_two_eq_sqrt (K : DisKinematics V) (hq : K.q.transversePart = 0)
    (hqz : 0 ≤ K.q (Sum.inr 2)) :
    K.q (Sum.inr 2) = √(K.q.timeComponent ^ 2 + K.Q2 η) := by
  calc
    K.q (Sum.inr 2) = √((K.q (Sum.inr 2)) ^ 2) := (Real.sqrt_sq hqz).symm
    _ = √(K.q.timeComponent ^ 2 + K.Q2 η) := by
      congr 1
      rw [K.Q2_def, ContinuousLinearMap.toBilinForm_apply,
        minkowskiProduct_self_eq_timeComponent_inr_two_transversePart, hq, norm_zero]
      ring

end EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics
