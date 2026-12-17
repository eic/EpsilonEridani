/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial

/-!
# Components of Lorentz-transformed rank-two tensors

The Lorentz group acts on each index of a rank-two contravariant tensor. The component formula
applies to arbitrary elements of `Vector d ⊗[ℝ] Vector d`, including electromagnetic field
strengths at a point.
-/

public section

open Lorentz TensorProduct TensorSpecies Tensor Tensorial

namespace EpsilonEridani.LorentzGroup

-- Adapted from the tensor induction in Physlib's
-- Electromagnetism.ElectromagneticPotential.toFieldStrength_eval_equivariant.

/-- Compute the transformed basis coefficients of an arbitrary rank-two contravariant tensor
by applying the Lorentz matrix to each index. -/
theorem tensorProduct_repr_smul {d : ℕ} (Λ : LorentzGroup d)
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

end EpsilonEridani.LorentzGroup
