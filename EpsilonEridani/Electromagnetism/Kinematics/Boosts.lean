/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Electromagnetism.Kinematics.Boosts
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.TensorialExtensions

/-!
# Boosting a purely electric field strength

An inverse boost along spatial coordinate zero induces a magnetic field perpendicular to
the transverse electric field, with magnitude `|β|` times its magnitude. These are pointwise
statements about the tensor in units with light speed one, so they also apply to fields
with singular sources. For the differentiable-potential formulation, see Physlib's
`ElectromagneticPotential.magneticFieldMatrix_x_boost_of_rest_zero`. The tensor component
calculation uses `EpsilonEridani.tensorProduct_repr_smul`.
-/

public section

noncomputable section

open Lorentz LorentzGroup TensorProduct TensorSpecies Tensor Tensorial
open scoped InnerProductSpace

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
theorem transverseElectricField_eq (F : Vector 3 ⊗[ℝ] Vector 3) :
    transverseElectricField F = WithLp.toLp 2 ![0, electricField F 1, electricField F 2] :=
  (rfl)

variable {β : ℝ} (hβ : |β| < 1) (F : Vector 3 ⊗[ℝ] Vector 3)
  (hF : ∀ i j : Fin 3, toScalar {F | [Sum.inr i] [Sum.inr j]}ᵀ = 0)
  (hskew : ∀ i : Fin 3, toScalar {F | [Sum.inr i] [Sum.inl 0]}ᵀ =
    -toScalar {F | [Sum.inl 0] [Sum.inr i]}ᵀ)

include hF hskew

local notation "F'" => (boost (0 : Fin 3) β hβ)⁻¹ • F

/-- For a purely electric rest tensor, the inverse boost induces the magnetic field
`β e₀ × E⊥`, where `e₀` points along spatial coordinate zero. The mixed time-space components
of the rest tensor are assumed antisymmetric. -/
theorem magneticField_inv_x_boost_eq :
    magneticField F' = β • WithLp.toLp 2
      ![0, -transverseElectricField F' 2,
        transverseElectricField F' 1] := by
  classical
  ext i
  simp only [magneticField_apply, transverseElectricField_eq,
    electricField_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    Vector.toScalar_eval_eval_eq_tensorProduct_repr]
  simp only [Vector.toScalar_eval_eval_eq_tensorProduct_repr] at hF hskew
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      boost_inverse, tensorProduct_repr_smul] <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, boost, hF, hskew] <;> ring

/-- The transverse electric and magnetic fields of a boosted purely electric rest tensor
are orthogonal. -/
theorem inner_transverseElectricField_magneticField_inv_x_boost :
    ⟪transverseElectricField F', magneticField F'⟫_ℝ = 0 := by
  rw [magneticField_inv_x_boost_eq hβ F hF hskew]
  simp [PiLp.inner_apply, PiLp.smul_apply, Fin.sum_univ_three]
  ring

/-- The magnetic field magnitude of a boosted purely electric rest tensor is `|β|`
times its transverse electric field magnitude. -/
theorem norm_magneticField_inv_x_boost_eq :
    ‖magneticField F'‖ = |β| * ‖transverseElectricField F'‖ := by
  rw [magneticField_inv_x_boost_eq hβ F hF hskew]
  simp [-electricField_apply, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    transverseElectricField_eq,
    add_comm]

/-- The magnitude mismatch of the transverse electric and magnetic fields of a boosted
purely electric rest tensor is the transverse electric magnitude divided by `γ² (1 + |β|)`. -/
theorem norm_transverseElectricField_sub_norm_magneticField_inv_x_boost :
    ‖transverseElectricField F'‖ - ‖magneticField F'‖ =
      ‖transverseElectricField F'‖ / γ β ^ 2 / (1 + |β|) := by
  have h : 1 - |β| = (1 - β ^ 2) / (1 + |β|) := by
    apply (eq_div_iff (by positivity)).2
    nlinarith [sq_abs β]
  rw [norm_magneticField_inv_x_boost_eq hβ F hF hskew, ← one_sub_mul, h, γ_sq β hβ]
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  ring

/-- The transverse electric and magnetic field magnitudes of a boosted purely electric rest
tensor differ by at most the transverse electric magnitude divided by `γ²`. -/
theorem norm_transverseElectricField_sub_norm_magneticField_inv_x_boost_le :
    ‖transverseElectricField F'‖ - ‖magneticField F'‖ ≤
      ‖transverseElectricField F'‖ / γ β ^ 2 := by
  rw [norm_transverseElectricField_sub_norm_magneticField_inv_x_boost
    hβ F hF hskew]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (abs_nonneg β))

end EpsilonEridani.Electromagnetism.FieldStrength
