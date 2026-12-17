/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
public import EpsilonEridani.Electromagnetism.Kinematics.FieldStrength
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.TensorialExtensions

/-!
# Boosting a purely electric field strength

An inverse boost along spatial coordinate zero induces a magnetic field perpendicular to
the transverse electric field, with magnitude `|β|` times its magnitude. These are pointwise
statements about the tensor in units with light speed one, so they also apply to fields
with singular sources. For the differentiable-potential formulation, see Physlib's
`ElectromagneticPotential.magneticFieldMatrix_x_boost_of_rest_zero`. These identities give
the magnetic field and its magnitude directly in terms of the transformed transverse electric
field.
-/

public section

noncomputable section

open Lorentz LorentzGroup TensorProduct TensorSpecies Tensor Tensorial
open scoped InnerProductSpace

namespace EpsilonEridani.Electromagnetism.FieldStrength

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
      boost_inverse, EpsilonEridani.LorentzGroup.tensorProduct_repr_smul] <;>
    simp (disch := decide) [Fintype.sum_sum_type, Fin.sum_univ_three, boost_inr_other_inl_0,
      boost_inr_self_inr_other, boost_inr_other_inr, hF, hskew] <;> ring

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
