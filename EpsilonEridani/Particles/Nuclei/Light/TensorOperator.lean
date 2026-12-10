/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QuantumMechanics.AngularMomentum.SpinHalfExtensions
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.CrossProduct
import EpsilonEridani.Mathematics.RepresentationTheory.Sl2.TensorHighestWeightExtensions
import EpsilonEridani.QuantumMechanics.AngularMomentum.AdditionExtensions
import EpsilonEridani.Relativity.PauliMatrices.SelfAdjointExtensions
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The tensor operator of two nucleons

The tensor force between two nucleons is carried by the operator

`S₁₂(r̂) = 3 (σ(1) · r̂) (σ(2) · r̂) - σ(1) · σ(2)`

on the spin space `ℂ² ⊗ ℂ²` of the pair, where `r̂` is the unit vector along the relative position
and `σ(1)`, `σ(2)` are the Pauli matrices of the two nucleons. It is the contraction of the
traceless symmetric rank-two tensor `3 r̂ᵢ r̂ⱼ - δᵢⱼ` with the spin tensor `σᵢ(1) σⱼ(2)`, and it is
the operator that couples the `³S₁` and `³D₁` channels of the deuteron.

This file defines `tensorOperator a`, for an arbitrary real three-vector `a`, as the homogeneous
quadratic form `3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)`, so that `tensorOperator r̂` is
`S₁₂(r̂)` for a unit vector `r̂` and `tensorOperator (c • a) = c² • tensorOperator a`
(`tensorOperator_smul`): the operator depends on `a` only through its direction, up to the factor
`|a|²`. The spin operators `σ · a` are Physlib's `PauliMatrix.vectorMatrix a`, acting on
`ℂ² = EuclideanSpace ℂ (Fin 2)` through `Matrix.toEuclideanLin` as in
`EpsilonEridani.QuantumMechanics.AngularMomentum.SpinHalfExtensions`.

The results are the spin-space properties of the tensor operator:

* it is the traceless symmetric contraction `Σᵢⱼ (3 aᵢ aⱼ - (a · a) δᵢⱼ) σᵢ ⊗ σⱼ`
  (`tensorOperator_eq_sum`), it is self-adjoint (`isSelfAdjoint_tensorOperator`) and traceless
  (`trace_tensorOperator`), and it is symmetric under the exchange `P₁₂` of the two nucleons
  (`commute_tensorOperator_comm`);
* it annihilates the spin singlet and preserves the spin triplet: its products with the
  antisymmetrizer of `ℂ² ⊗ ℂ²` vanish (`tensorOperator_mul_antisymmetrizer`,
  `antisymmetrizer_mul_tensorOperator`), and it is unchanged by the symmetrizer
  (`tensorOperator_mul_symmetrizer`, `symmetrizer_mul_tensorOperator`). So the tensor force acts
  only between nucleons of total spin one;
* in terms of the total spin `S` of the pair and its component `S · a` along `a`
  (`totalSpinAlong a`), `S₁₂ = 2 (3 (S · a)² - (a · a) S²)`
  (`tensorOperator_eq_totalSpinAlong`);
* it satisfies `S₁₂² = -2 (a · a) S₁₂ + 8 (a · a)² Π₁`, where `Π₁` is the projector onto the
  spin triplet (`tensorOperator_mul_self`). For a unit vector its eigenvalues on the triplet are
  therefore among the roots `2` and `-4` of `x² + 2 x - 8`.

The tensor operator does not commute with the total spin: rotating the spins alone about an axis
`b` changes it, `[S · b, S₁₂(a)] = 3 i ((σ · (b × a)) ⊗ (σ · a) + (σ · a) ⊗ (σ · (b × a)))`
(`totalSpinAlong_mul_tensorOperator_sub`), which is nonzero in general
(`not_commute_totalSpinAlong_tensorOperator`). The change is exactly the one produced by rotating
the vector `a` instead: `S₁₂(a + t (b × a)) = S₁₂(a) - i t [S · b, S₁₂(a)] + t² S₁₂(b × a)`
(`tensorOperator_add_smul_cross`), and `a + t (b × a)` is `a` rotated about `b` by the angle `t`
to first order. Since the orbital angular momentum `L · b` acts on a function of the relative
position as the generator of that rotation, this is the spin-space content of the statement that
`S₁₂` commutes with the total angular momentum `J = L + S` but with neither `L` nor `S` alone.
The tensor operator does commute with the spin component along its own axis
(`commute_totalSpinAlong_tensorOperator`). The orbital space itself is not formalised here.

## Main definitions

* `EpsilonEridani.Particles.Nuclei.tensorOperator a`: the tensor operator
  `3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)` on `ℂ² ⊗ ℂ²`.
* `EpsilonEridani.Particles.Nuclei.totalSpinAlong b`: the component `S · b` of the total spin of
  two spin-`1/2` particles.

## References

* A. Bohr and B. R. Mottelson, *Nuclear Structure*, vol. I, Benjamin (1969), Section 2-5.
* J. M. Blatt and V. F. Weisskopf, *Theoretical Nuclear Physics*, Wiley (1952), Chapter II.
-/

public section

open Matrix TensorProduct PauliMatrix PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation

namespace EpsilonEridani.Particles.Nuclei

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

local notation "P₁₂" => LinearEquiv.toLinearMap (TensorProduct.comm ℂ ℂ² ℂ²)

/-! ### The tensor operator -/

/-- The tensor operator `S₁₂ = 3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)` of two nucleons
on their spin space `ℂ² ⊗ ℂ²`, for a real three-vector `a`. For a unit vector `a = r̂` along the
relative position this is the operator `S₁₂(r̂)` of the tensor force; in general it is
`|a|² S₁₂(a / |a|)`. -/
noncomputable def tensorOperator (a : Fin 3 → ℝ) : Module.End ℂ (ℂ² ⊗[ℂ] ℂ²) :=
  (3 : ℂ) • map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) -
    ((a ⬝ᵥ a : ℝ) : ℂ) • ∑ i : Fin 3, map (toEuclideanLin (pauliMatrix (Sum.inr i)))
      (toEuclideanLin (pauliMatrix (Sum.inr i)))

/-- The defining formula `S₁₂ = 3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)`. -/
theorem tensorOperator_def (a : Fin 3 → ℝ) :
    tensorOperator a =
      (3 : ℂ) • map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) -
        ((a ⬝ᵥ a : ℝ) : ℂ) • ∑ i : Fin 3, map (toEuclideanLin (pauliMatrix (Sum.inr i)))
          (toEuclideanLin (pauliMatrix (Sum.inr i))) :=
  (rfl)

/-- The tensor operator in terms of the exchange `P₁₂` of the two spins, through
`σ(1) · σ(2) = 2 P₁₂ - 1`: `S₁₂ = 3 (σ(1) · a) (σ(2) · a) - (a · a) (2 P₁₂ - 1)`. -/
theorem tensorOperator_eq_comm (a : Fin 3 → ℝ) :
    tensorOperator a =
      (3 : ℂ) • map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) -
        ((a ⬝ᵥ a : ℝ) : ℂ) • ((2 : ℂ) • P₁₂ - 1) := by
  rw [tensorOperator_def, sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr]

/-- The tensor operator is the contraction of the traceless symmetric tensor
`3 aᵢ aⱼ - (a · a) δᵢⱼ` with the spin tensor `σᵢ(1) σⱼ(2)`. -/
theorem tensorOperator_eq_sum (a : Fin 3 → ℝ) :
    tensorOperator a = ∑ i : Fin 3, ∑ j : Fin 3,
      ((3 * a i * a j - if i = j then a ⬝ᵥ a else 0 : ℝ) : ℂ) •
        map (toEuclideanLin (pauliMatrix (Sum.inr i)))
          (toEuclideanLin (pauliMatrix (Sum.inr j))) := by
  simp only [tensorOperator_def, vectorMatrix, Fin.sum_univ_three, map_add, map_smul,
    map_add_left, map_add_right, map_smul_left, map_smul_right]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, sub_zero]
  module

/-- The tensor operator is homogeneous of degree two: `S₁₂(c a) = c² S₁₂(a)`. In particular it
depends on `a` only through its direction, up to the factor `|a|²`. -/
@[simp]
theorem tensorOperator_smul (c : ℝ) (a : Fin 3 → ℝ) :
    tensorOperator (c • a) = ((c : ℂ) ^ 2) • tensorOperator a := by
  have hv : vectorMatrix (c • a) = (c : ℂ) • vectorMatrix a := by
    simp only [vectorMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
  rw [tensorOperator_def, tensorOperator_def, hv, map_smul, map_smul_left, map_smul_right,
    smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.ofReal_mul]
  module

/-- The tensor operator is self-adjoint. -/
theorem isSelfAdjoint_tensorOperator (a : Fin 3 → ℝ) : IsSelfAdjoint (tensorOperator a) := by
  have hσ (c : Fin 3 → ℝ) : LinearMap.adjoint (toEuclideanLin (vectorMatrix c)) =
      toEuclideanLin (vectorMatrix c) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    simp [vectorMatrix, conjTranspose_sum, pauliMatrix_selfAdjoint]
  have hi (i : Fin 3) : LinearMap.adjoint (toEuclideanLin (pauliMatrix (Sum.inr i))) =
      toEuclideanLin (pauliMatrix (Sum.inr i)) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, pauliMatrix_selfAdjoint]
  rw [LinearMap.isSelfAdjoint_iff', tensorOperator_def, map_sub, map_smulₛₗ, map_smulₛₗ, map_sum]
  simp only [TensorProduct.adjoint_map, hσ, hi, Complex.conj_ofReal, map_ofNat]

/-- The tensor operator is traceless. -/
@[simp]
theorem trace_tensorOperator (a : Fin 3 → ℝ) :
    LinearMap.trace ℂ (ℂ² ⊗[ℂ] ℂ²) (tensorOperator a) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b), tensorOperator_eq_comm]
  simp only [map_sub, map_smul, LinearMap.toMatrix_one, TensorProduct.toMatrix_comm,
    TensorProduct.toMatrix_map, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, b]
  simp [Matrix.trace, Fintype.sum_prod_type, vectorMatrix, Fin.sum_univ_three, pauliMatrix,
    Matrix.one_apply]
  ring

/-! ### Exchange symmetry and the spin singlet and triplet -/

/-- The tensor operator is symmetric under the exchange of the two nucleons: it commutes with
`P₁₂`. -/
theorem commute_tensorOperator_comm (a : Fin 3 → ℝ) : Commute (tensorOperator a) P₁₂ := by
  have hB : Commute (map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)))
      P₁₂ := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, map_comp_comm_eq]
  rw [tensorOperator_eq_comm]
  exact (hB.smul_left _).sub_left
    ((((Commute.refl _).smul_left _).sub_left (Commute.one_left _)).smul_left _)

/-- The tensor operator annihilates the spin singlet: `S₁₂ A = 0` for the antisymmetrizer `A` of
`ℂ² ⊗ ℂ²`. -/
@[simp]
theorem tensorOperator_mul_antisymmetrizer (a : Fin 3 → ℝ) :
    tensorOperator a * antisymmetrizer ℂ ℂ² = 0 := by
  have h := tensorProductMap_toEuclideanLin_vectorMatrix_mul_comm a
  rw [tensorOperator_eq_comm, antisymmetrizer_def]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub, h,
    comm_mul_comm]
  module

/-- The spin singlet is orthogonal to the range of the tensor operator: `A S₁₂ = 0` for the
antisymmetrizer `A` of `ℂ² ⊗ ℂ²`. -/
@[simp]
theorem antisymmetrizer_mul_tensorOperator (a : Fin 3 → ℝ) :
    antisymmetrizer ℂ ℂ² * tensorOperator a = 0 := by
  have h := tensorProductMap_toEuclideanLin_vectorMatrix_mul_comm a
  rw [Module.End.mul_eq_comp, map_comp_comm_eq, ← Module.End.mul_eq_comp] at h
  rw [tensorOperator_eq_comm, antisymmetrizer_def]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub, h,
    comm_mul_comm]
  module

/-- The tensor operator preserves the spin triplet: `S₁₂ Π₁ = S₁₂` for the symmetrizer `Π₁` of
`ℂ² ⊗ ℂ²`. -/
@[simp]
theorem tensorOperator_mul_symmetrizer (a : Fin 3 → ℝ) :
    tensorOperator a * symmetrizer ℂ ℂ² = tensorOperator a := by
  rw [symmetrizer_eq_one_sub_antisymmetrizer, mul_sub, tensorOperator_mul_antisymmetrizer,
    mul_one, sub_zero]

/-- The range of the tensor operator lies in the spin triplet: `Π₁ S₁₂ = S₁₂` for the
symmetrizer `Π₁` of `ℂ² ⊗ ℂ²`. -/
@[simp]
theorem symmetrizer_mul_tensorOperator (a : Fin 3 → ℝ) :
    symmetrizer ℂ ℂ² * tensorOperator a = tensorOperator a := by
  rw [symmetrizer_eq_one_sub_antisymmetrizer, sub_mul, antisymmetrizer_mul_tensorOperator,
    one_mul, sub_zero]

/-- The square of the tensor operator: `S₁₂² = -2 (a · a) S₁₂ + 8 (a · a)² Π₁`, where `Π₁` is
the symmetrizer of `ℂ² ⊗ ℂ²`, the projector onto the spin triplet. For a unit vector `a` this is
`S₁₂² = 6 + 2 σ(1) · σ(2) - 2 S₁₂`, and on the triplet `S₁₂² + 2 S₁₂ - 8 = 0`. -/
theorem tensorOperator_mul_self (a : Fin 3 → ℝ) :
    tensorOperator a * tensorOperator a =
      -(2 * ((a ⬝ᵥ a : ℝ) : ℂ)) • tensorOperator a +
        (8 * ((a ⬝ᵥ a : ℝ) : ℂ) ^ 2) • symmetrizer ℂ ℂ² := by
  rw [tensorOperator_eq_comm, symmetrizer_def]
  set B := map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a))
  have hBP : B * P₁₂ = B + ((a ⬝ᵥ a : ℝ) : ℂ) • (1 - P₁₂) :=
    tensorProductMap_toEuclideanLin_vectorMatrix_mul_comm a
  have hPB : P₁₂ * B = B * P₁₂ := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, map_comp_comm_eq]
  have hBB : B * B = ((a ⬝ᵥ a : ℝ) : ℂ) ^ 2 • 1 := by
    rw [← TensorProduct.map_mul, toEuclideanLin_vectorMatrix_mul_self, map_smul_left,
      map_smul_right, TensorProduct.map_one, smul_smul, pow_two]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
    hPB, hBP, hBB, comm_mul_comm, invOf_eq_inv]
  module

/-! ### The total spin -/

/-- The component `S · b = b₁ S₁ + b₂ S₂ + b₃ S₃` of the total spin of two spin-`1/2` particles
along a real three-vector `b`, where `S₁, S₂, S₃` are the components of the coupled
representation `tensor pauliSpinHalf pauliSpinHalf` on `ℂ² ⊗ ℂ²`. -/
noncomputable def totalSpinAlong (b : Fin 3 → ℝ) : Module.End ℂ (ℂ² ⊗[ℂ] ℂ²) :=
  (b 0 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).Jx +
    (b 1 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).Jy +
      (b 2 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).Jz

/-- The defining formula `S · b = b₁ S₁ + b₂ S₂ + b₃ S₃`. -/
theorem totalSpinAlong_def (b : Fin 3 → ℝ) :
    totalSpinAlong b = (b 0 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).Jx +
      (b 1 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).Jy +
        (b 2 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).Jz :=
  (rfl)

/-- The total spin along `b` in terms of the Pauli matrices of the two particles:
`S · b = (σ(1) · b + σ(2) · b) / 2`. -/
theorem totalSpinAlong_eq (b : Fin 3 → ℝ) :
    totalSpinAlong b = (2 : ℂ)⁻¹ • ((toEuclideanLin (vectorMatrix b)).rTensor ℂ² +
      (toEuclideanLin (vectorMatrix b)).lTensor ℂ²) := by
  simp only [totalSpinAlong_def, tensor_Jx, tensor_Jy, tensor_Jz, diagEnd_eq_rTensor_add_lTensor,
    pauliSpinHalf_Jx, pauliSpinHalf_Jy, pauliSpinHalf_Jz, pauliSpinGen_def, vectorMatrix,
    Fin.sum_univ_three, map_add, map_smul, LinearMap.rTensor_add, LinearMap.lTensor_add,
    LinearMap.rTensor_smul, LinearMap.lTensor_smul]
  module

/-- The tensor operator in terms of the total spin `S` of the pair:
`S₁₂ = 2 (3 (S · a)² - (a · a) S²)`. -/
theorem tensorOperator_eq_totalSpinAlong (a : Fin 3 → ℝ) :
    tensorOperator a = (6 : ℂ) • (totalSpinAlong a * totalSpinAlong a) -
      (2 * ((a ⬝ᵥ a : ℝ) : ℂ)) • (tensor pauliSpinHalf pauliSpinHalf).Jsq := by
  rw [totalSpinAlong_eq, Jsq_tensor_pauliSpinHalf, symmetrizer_def, tensorOperator_eq_comm]
  set Y := toEuclideanLin (vectorMatrix a)
  have hYY : Y * Y = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := toEuclideanLin_vectorMatrix_mul_self a
  have hrr : Y.rTensor ℂ² * Y.rTensor ℂ² = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
    rw [← LinearMap.rTensor_mul, hYY, LinearMap.rTensor_smul, Module.End.one_eq_id,
      LinearMap.rTensor_id, Module.End.one_eq_id]
  have hll : Y.lTensor ℂ² * Y.lTensor ℂ² = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
    rw [← LinearMap.lTensor_mul, hYY, LinearMap.lTensor_smul, Module.End.one_eq_id,
      LinearMap.lTensor_id, Module.End.one_eq_id]
  have hrl : Y.rTensor ℂ² * Y.lTensor ℂ² = map Y Y := by
    rw [Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor]
  have hlr : Y.lTensor ℂ² * Y.rTensor ℂ² = map Y Y := by
    rw [Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor]
  simp only [smul_mul_smul_comm, add_mul, mul_add, hrr, hll, hrl, hlr, invOf_eq_inv]
  module

/-- The commutator of the total spin along `b` with the tensor operator:
`[S · b, S₁₂(a)] = 3 i ((σ · (b × a)) ⊗ (σ · a) + (σ · a) ⊗ (σ · (b × a)))`. -/
theorem totalSpinAlong_mul_tensorOperator_sub (a b : Fin 3 → ℝ) :
    totalSpinAlong b * tensorOperator a - tensorOperator a * totalSpinAlong b =
      (3 * Complex.I) • (map (toEuclideanLin (vectorMatrix (b ⨯₃ a)))
          (toEuclideanLin (vectorMatrix a)) +
        map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix (b ⨯₃ a)))) := by
  rw [totalSpinAlong_eq, tensorOperator_eq_comm]
  set X := toEuclideanLin (vectorMatrix b)
  set Y := toEuclideanLin (vectorMatrix a)
  set Z := toEuclideanLin (vectorMatrix (b ⨯₃ a))
  have hc : X * Y = Y * X + (2 * Complex.I) • Z := by
    rw [← sub_eq_iff_eq_add']
    simp only [X, Y, Z, Module.End.mul_eq_comp, ← toLpLin_mul_same, ← map_sub,
      vectorMatrix_commutator, map_smul]
  have hXP : (X.rTensor ℂ² + X.lTensor ℂ²) * P₁₂ = P₁₂ * (X.rTensor ℂ² + X.lTensor ℂ²) :=
    (commute_rTensor_add_lTensor_comm X).eq
  have h1 : (X.rTensor ℂ² + X.lTensor ℂ²) * map Y Y = map (X * Y) Y + map Y (X * Y) := by
    simp only [add_mul, Module.End.mul_eq_comp, LinearMap.rTensor_comp_map,
      LinearMap.lTensor_comp_map]
  have h2 : map Y Y * (X.rTensor ℂ² + X.lTensor ℂ²) = map (Y * X) Y + map Y (Y * X) := by
    simp only [mul_add, Module.End.mul_eq_comp, LinearMap.map_comp_rTensor,
      LinearMap.map_comp_lTensor]
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_one, one_mul, h1, h2,
    hXP, hc, map_add_left, map_add_right, map_smul_left, map_smul_right]
  module

/-- The tensor operator commutes with the total spin along its own axis: `[S · a, S₁₂(a)] = 0`.
-/
theorem commute_totalSpinAlong_tensorOperator (a : Fin 3 → ℝ) :
    Commute (totalSpinAlong a) (tensorOperator a) := by
  have h := totalSpinAlong_mul_tensorOperator_sub a a
  have h0 : vectorMatrix (0 : Fin 3 → ℝ) = 0 := by simp [vectorMatrix]
  rw [cross_self, h0, map_zero, TensorProduct.map_zero_left, map_zero_right, add_zero,
    smul_zero, sub_eq_zero] at h
  exact h

/-- Rotating the spins about `b` changes the tensor operator as rotating its vector does: since
`a + t (b × a)` is `a` rotated about `b` by the angle `t` to first order,
`S₁₂(a + t (b × a)) = S₁₂(a) - i t [S · b, S₁₂(a)] + t² S₁₂(b × a)`
identifies `-i [S · b, S₁₂(a)]` as the first-order change of `S₁₂` under that rotation of `a`. -/
theorem tensorOperator_add_smul_cross (a b : Fin 3 → ℝ) (t : ℝ) :
    tensorOperator (a + t • (b ⨯₃ a)) = tensorOperator a -
      ((t : ℂ) * Complex.I) • (totalSpinAlong b * tensorOperator a -
        tensorOperator a * totalSpinAlong b) + ((t : ℂ) ^ 2) • tensorOperator (b ⨯₃ a) := by
  have hv : vectorMatrix (a + t • (b ⨯₃ a)) =
      vectorMatrix a + (t : ℂ) • vectorMatrix (b ⨯₃ a) := by
    simp only [vectorMatrix, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, add_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have hd : (a + t • (b ⨯₃ a)) ⬝ᵥ (a + t • (b ⨯₃ a)) =
      a ⬝ᵥ a + t ^ 2 * ((b ⨯₃ a) ⬝ᵥ (b ⨯₃ a)) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_cross_self,
      smul_eq_mul]
    rw [dotProduct_comm (b ⨯₃ a) a, dot_cross_self]
    ring
  have hI : ((t : ℂ) * Complex.I) * (3 * Complex.I) = -(3 * t) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [totalSpinAlong_mul_tensorOperator_sub, smul_smul, hI, tensorOperator_def,
    tensorOperator_def a, tensorOperator_def (b ⨯₃ a), hv, hd]
  simp only [map_add, map_smul, map_add_left, map_add_right, map_smul_left, map_smul_right,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  module

/-- The tensor operator does not commute with the total spin: the spin component along the third
axis does not commute with the tensor operator along the first axis. -/
theorem not_commute_totalSpinAlong_tensorOperator :
    ¬ Commute (totalSpinAlong ![0, 0, 1]) (tensorOperator ![1, 0, 0]) := by
  intro h
  have h' := totalSpinAlong_mul_tensorOperator_sub ![1, 0, 0] ![0, 0, 1]
  rw [h.eq, sub_self] at h'
  -- Compare the entries `((1, 1), (0, 0))` of both sides in the product basis.
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have := congrFun (congrFun
    (congrArg (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)) h') (1, 1)) (0, 0)
  simp only [map_zero, map_smul, map_add, TensorProduct.toMatrix_map,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, b] at this
  simp [vectorMatrix, Fin.sum_univ_three, pauliMatrix, cross_apply] at this

end EpsilonEridani.Particles.Nuclei
