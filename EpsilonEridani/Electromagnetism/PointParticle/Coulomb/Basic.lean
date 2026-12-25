/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions

/-!
# Static Coulomb field strength

The rest-frame Coulomb field of a point charge is purely electric. We describe its field-strength
tensor in units with light speed one and record its components and their antisymmetry.

The component signs agree with Physlib's `electricField_eq_toFieldStrength_eval`.
-/

public section

noncomputable section

open Lorentz TensorProduct TensorSpecies Tensor Tensorial

namespace EpsilonEridani.Electromagnetism

/-- The static Coulomb field strength in the Physlib convention `F⁰ⁱ = -Eᵢ` with `c = 1`.
The Coulomb coefficient `q` includes the electrostatic constant. The field formula applies away
from the origin, where the denominator is nonzero. -/
def coulombFieldStrength (q : ℝ) (x : SpaceTime) : Lorentz.Vector 3 ⊗[ℝ] Lorentz.Vector 3 :=
  (q / ‖x.space‖ ^ 3) •
    (Vector.ofSpatialComponent x.spatialPart ⊗ₜ[ℝ] Vector.basis (Sum.inl 0) -
      Vector.basis (Sum.inl 0) ⊗ₜ[ℝ] Vector.ofSpatialComponent x.spatialPart)

/-- The static field is the antisymmetric tensor product of the spatial displacement and time axis,
scaled by `q / ‖x.space‖³`. -/
theorem coulombFieldStrength_def (q : ℝ) (x : SpaceTime) :
    coulombFieldStrength q x = (q / ‖x.space‖ ^ 3) •
      (Vector.ofSpatialComponent x.spatialPart ⊗ₜ[ℝ] Vector.basis (Sum.inl 0) -
        Vector.basis (Sum.inl 0) ⊗ₜ[ℝ] Vector.ofSpatialComponent x.spatialPart) :=
  (rfl)

/-- The coefficient of the static Coulomb field strength at spacetime indices `μ, ν`. -/
theorem coulombFieldStrength_eval (q : ℝ) (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {coulombFieldStrength q x | [μ] [ν]}ᵀ =
      (q / ‖x.space‖ ^ 3) * (μ.elim (fun _ ↦ 0) (fun i ↦ x (Sum.inr i)) *
        ν.elim (fun _ ↦ 1) (fun _ ↦ 0) - μ.elim (fun _ ↦ 1) (fun _ ↦ 0) *
        ν.elim (fun _ ↦ 0) (fun i ↦ x (Sum.inr i))) := by
  rw [Vector.toScalar_eval_eval_eq_tensorProduct_repr, coulombFieldStrength]
  cases μ <;> cases ν <;>
    simp [Module.Basis.tensorProduct_repr_tmul_apply, Vector.ofSpatialComponent,
      Finsupp.single_apply, Fin.eq_zero, eq_comm]

-- Apply the component rules before `Fin.succAbove_zero` simplifies the implicit tensor indices.
/-- The static Coulomb field has no spatial-spatial field-strength components. -/
@[simp↓]
theorem coulombFieldStrength_eval_inr_inr (q : ℝ) (x : SpaceTime) (i j : Fin 3) :
    toScalar {coulombFieldStrength q x | [Sum.inr i] [Sum.inr j]}ᵀ = 0 := by
  rw [coulombFieldStrength_eval]
  simp

/-- The static Coulomb field strength is antisymmetric in its spacetime indices. -/
theorem coulombFieldStrength_eval_antisymm (q : ℝ) (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {coulombFieldStrength q x | [μ] [ν]}ᵀ =
      -toScalar {coulombFieldStrength q x | [ν] [μ]}ᵀ := by
  rw [coulombFieldStrength_eval, coulombFieldStrength_eval]
  ring

/-- The space-time component of the rest tensor is the negative of its time-space component. -/
@[simp↓]
theorem coulombFieldStrength_eval_inr_inl (q : ℝ) (x : SpaceTime) (i : Fin 3) :
    toScalar {coulombFieldStrength q x | [Sum.inr i] [Sum.inl 0]}ᵀ =
      -toScalar {coulombFieldStrength q x | [Sum.inl 0] [Sum.inr i]}ᵀ :=
  coulombFieldStrength_eval_antisymm q x (Sum.inr i) (Sum.inl 0)

end EpsilonEridani.Electromagnetism
