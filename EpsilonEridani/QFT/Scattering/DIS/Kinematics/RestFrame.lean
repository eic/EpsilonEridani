/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront

/-!
# Virtual photon momentum in DIS

For a photon with zero transverse momentum and nonnegative momentum along the third axis,
its energy and virtuality determine its longitudinal momentum.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics

open Lorentz.Vector EpsilonEridani.LightFront
open scoped Real

local notation "V" => Lorentz.Vector 3
local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- For a photon directed along the positive third axis, its longitudinal momentum is
`√(ν² + Q²)`, where `ν` is its energy. -/
lemma q_inr_two_eq_sqrt (K : DisKinematics V) (hq : K.q.transversePart = 0)
    (hqz : 0 ≤ K.q (Sum.inr 2)) :
    K.q (Sum.inr 2) = √(K.q.timeComponent ^ 2 + K.Q2 η) := by
  simpa only [Q2_def, ContinuousLinearMap.toBilinForm_apply, sub_eq_add_neg] using
    inr_two_eq_sqrt_of_transversePart_eq_zero hq hqz

end EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics
