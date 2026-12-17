/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Electric and magnetic components of a field-strength tensor

The component signs use Physlib's convention with light speed one. The transverse electric
field is taken relative to spatial coordinate zero.
-/

public section

noncomputable section

open Lorentz TensorProduct TensorSpecies Tensor Tensorial

namespace EpsilonEridani.Electromagnetism.FieldStrength

/-- The electric field at one point, read from `F⁰ⁱ` in Physlib's convention with `c = 1`. -/
def electricField {d : ℕ} (F : Vector d ⊗[ℝ] Vector d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ -toScalar {F | [Sum.inl 0] [Sum.inr i]}ᵀ

/-- An electric-field component in terms of the time-space tensor component. -/
@[simp]
theorem electricField_apply {d : ℕ} (F : Vector d ⊗[ℝ] Vector d) (i : Fin d) :
    electricField F i = -toScalar {F | [Sum.inl 0] [Sum.inr i]}ᵀ :=
  (rfl)

/-- The magnetic field at one point, using Physlib's cyclic spatial index convention. -/
def magneticField (F : Vector 3 ⊗[ℝ] Vector 3) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ -toScalar {F | [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ

/-- A magnetic-field component in terms of the cyclic spatial tensor component. -/
@[simp]
theorem magneticField_apply (F : Vector 3 ⊗[ℝ] Vector 3) (i : Fin 3) :
    magneticField F i = -toScalar {F | [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ :=
  (rfl)

/-- The electric field with its component along spatial coordinate zero set to zero. -/
def transverseElectricField (F : Vector 3 ⊗[ℝ] Vector 3) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, electricField F 1, electricField F 2]

/-- The transverse field keeps exactly the last two components of the electric field. -/
theorem transverseElectricField_def (F : Vector 3 ⊗[ℝ] Vector 3) :
    transverseElectricField F = WithLp.toLp 2 ![0, electricField F 1, electricField F 2] :=
  (rfl)

/-- The transverse electric field vanishes along spatial coordinate zero. -/
@[simp]
theorem transverseElectricField_apply_zero (F : Vector 3 ⊗[ℝ] Vector 3) :
    transverseElectricField F 0 = 0 :=
  (rfl)

/-- Away from spatial coordinate zero, the transverse field keeps the electric component. -/
@[simp]
theorem transverseElectricField_apply_of_ne_zero (F : Vector 3 ⊗[ℝ] Vector 3) (i : Fin 3)
    (hi : i ≠ 0) : transverseElectricField F i = electricField F i := by
  fin_cases i <;> simp_all [transverseElectricField_def]

end EpsilonEridani.Electromagnetism.FieldStrength
