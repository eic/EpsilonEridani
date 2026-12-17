/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Electromagnetism.Kinematics.Boosts

/-!
# Boosting a purely electric field strength

An inverse boost along spatial coordinate zero induces a magnetic field perpendicular to
the transverse electric field, with magnitude `|β|` times its magnitude. These are pointwise
statements about the tensor in units with light speed one, so they also apply to fields
with singular sources. For the differentiable-potential formulation, see Physlib's
`ElectromagneticPotential.magneticFieldMatrix_x_boost_of_rest_zero`. The tensor component
calculation follows `ElectromagneticPotential.toFieldStrength_eval_equivariant`.
-/

public section

noncomputable section

open Lorentz LorentzGroup TensorProduct TensorSpecies Tensor Tensorial
open scoped InnerProductSpace

namespace EpsilonEridani.Electromagnetism.FieldStrength

/-- The electric field at one point, read from `F⁰ⁱ` in Physlib's convention with `c = 1`. -/
@[expose] def electricField {d : ℕ} (F : Vector d ⊗[ℝ] Vector d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ -toScalar {F | [Sum.inl 0] [Sum.inr i]}ᵀ

/-- The magnetic field at one point, using Physlib's cyclic spatial index convention. -/
@[expose] def magneticField (F : Vector 3 ⊗[ℝ] Vector 3) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ -toScalar {F | [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ

/-- The electric field with its component along spatial coordinate zero set to zero. -/
@[expose] def transverseElectricField (F : Vector 3 ⊗[ℝ] Vector 3) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, electricField F 1, electricField F 2]

private theorem fieldStrength_repr_smul {d : ℕ} (Λ : LorentzGroup d)
    (F : Vector d ⊗[ℝ] Vector d) (μ ν : Fin 1 ⊕ Fin d) :
    (Vector.basis.tensorProduct Vector.basis).repr (Λ • F) (μ, ν) =
      ∑ κ, ∑ ρ, (Λ.1 μ κ * Λ.1 ν ρ) *
        (Vector.basis.tensorProduct Vector.basis).repr F (κ, ρ) := by
  induction F using TensorProduct.inductionOn with
  | tmul v w =>
    rw [Tensorial.smul_prod]
    simp only [Module.Basis.tensorProduct_repr_tmul_apply, Vector.basis_repr_apply, smul_eq_mul]
    rw [Vector.smul_eq_sum μ, Vector.smul_eq_sum ν, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  | add F G hF hG =>
    simp [smul_add, hF, hG, mul_add, Finset.sum_add_distrib]

variable {β : ℝ} (hβ : |β| < 1) (F : Vector 3 ⊗[ℝ] Vector 3)
  (hF : ∀ i j : Fin 3, toScalar {F | [Sum.inr i] [Sum.inr j]}ᵀ = 0)
  (hskew : ∀ i : Fin 3, toScalar {F | [Sum.inr i] [Sum.inl 0]}ᵀ =
    -toScalar {F | [Sum.inl 0] [Sum.inr i]}ᵀ)

include hF hskew

local notation "F'" => (boost (0 : Fin 3) β hβ)⁻¹ • F

/-- For a purely electric rest tensor, the inverse boost induces the magnetic field
`β e₀ × E⊥`, where `e₀` points along spatial coordinate zero. The mixed time-space components
of the rest tensor are assumed antisymmetric. -/
theorem magneticField_inv_boost_eq :
    magneticField F' = β • WithLp.toLp 2
      ![0, -transverseElectricField F' 2,
        transverseElectricField F' 1] := by
  classical
  ext i
  simp only [magneticField, transverseElectricField,
    electricField, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    Vector.toScalar_eval_eval_eq_tensorProduct_repr]
  simp only [Vector.toScalar_eval_eval_eq_tensorProduct_repr] at hF hskew
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      boost_inverse, fieldStrength_repr_smul] <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, boost, hF, hskew] <;> ring

/-- The transverse electric and magnetic fields of a boosted purely electric rest tensor
are orthogonal. -/
theorem inner_transverseElectricField_magneticField_inv_boost :
    ⟪transverseElectricField F', magneticField F'⟫_ℝ = 0 := by
  rw [magneticField_inv_boost_eq hβ F hF hskew]
  simp [PiLp.inner_apply, PiLp.smul_apply, Fin.sum_univ_three]
  ring

/-- The magnetic field magnitude of a boosted purely electric rest tensor is `|β|`
times its transverse electric field magnitude. -/
theorem norm_magneticField_inv_boost_eq :
    ‖magneticField F'‖ = |β| * ‖transverseElectricField F'‖ := by
  rw [magneticField_inv_boost_eq hβ F hF hskew]
  simp [norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three, transverseElectricField,
    add_comm]

/-- The magnitude mismatch of the transverse electric and magnetic fields of a boosted
purely electric rest tensor is the transverse electric magnitude divided by `γ² (1 + |β|)`. -/
theorem norm_transverseElectricField_sub_norm_magneticField_inv_boost :
    ‖transverseElectricField F'‖ - ‖magneticField F'‖ =
      ‖transverseElectricField F'‖ / γ β ^ 2 / (1 + |β|) := by
  have h : 1 - |β| = (1 - β ^ 2) / (1 + |β|) := by
    apply (eq_div_iff (by positivity)).2
    nlinarith [sq_abs β]
  rw [norm_magneticField_inv_boost_eq hβ F hF hskew, ← one_sub_mul, h, γ_sq β hβ]
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  ring

/-- The transverse electric and magnetic field magnitudes of a boosted purely electric rest
tensor differ by at most the transverse electric magnitude divided by `γ²`. -/
theorem norm_transverseElectricField_sub_norm_magneticField_inv_boost_le :
    ‖transverseElectricField F'‖ - ‖magneticField F'‖ ≤
      ‖transverseElectricField F'‖ / γ β ^ 2 := by
  rw [norm_transverseElectricField_sub_norm_magneticField_inv_boost
    hβ F hF hskew]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (abs_nonneg β))

end EpsilonEridani.Electromagnetism.FieldStrength
