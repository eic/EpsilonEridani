/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinHalf
public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinOrbit
public import EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.Symmetrizer.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Physlib.Relativity.PauliMatrices.Basic
public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import EpsilonEridani.Mathematics.RepresentationTheory.Sl2.TensorHighestWeightExtensions
import EpsilonEridani.QuantumMechanics.AngularMomentum.AdditionExtensions
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import EpsilonEridani.Relativity.PauliMatrices.SelfAdjointExtensions
import EpsilonEridani.Mathematics.InnerProductSpace.TensorProduct

/-!
# The spin-`1/2` angular momentum representation

The spin operators of a spin-`1/2` particle act on its spin space `ℂ² = EuclideanSpace ℂ (Fin 2)`
as half the spatial Pauli matrices: `S₁, S₂, S₃ = σ1 / 2, σ2 / 2, σ3 / 2`. In Lean the index is
`i : Fin 3`, and `pauliSpinGen i = pauliMatrix (Sum.inr i) / 2`, so `pauliSpinGen 0 = σ1 / 2`
is `S₁`. They satisfy `S₁ S₁ + S₂ S₂ + S₃ S₃ = 3/4` and the su(2) commutation relations
`[S₁, S₂] = i S₃` (cyclically), and so form an angular momentum representation `pauliSpinHalf`
of PhyslibAlpha, to which its general results on angular momentum, such as
`J² = J₁² + J₂² + 2 J₁ · J₂` on a tensor product
(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jsq_tensor`), apply.

For two spin-`1/2` systems the exchange identity `σ(1) · σ(2) = 2 P₁₂ - 1` of the Pauli matrices
(`PauliMatrix.sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr`, in
`EpsilonEridani.Relativity.PauliMatrices.SelfAdjointExtensions`), where `P₁₂ =
TensorProduct.comm` swaps the two tensor factors, gives the scalar product of their spins:
`S(1) · S(2) = (2 P₁₂ - 1) / 4`. Their total spin squared is then
`S² = S(1)² + S(2)² + 2 S(1) · S(2) = 1 + P₁₂`, twice the symmetrizer `TensorProduct.symmetrizer`
of `ℂ² ⊗ ℂ²`. On the antisymmetric part, the spin-singlet channel, and the symmetric part, the
spin-triplet channel, the total spin squared takes the values `S (S + 1) = 0` and `2`, and the
scalar product `S(1) · S(2) = (S² - 3/2) / 2` takes the values `-3/4` and `1/4`.

Neither the invariance of these channels under the total spin nor its ingredients are proved in
this file. The total spin acts on `ℂ² ⊗ ℂ²` through the diagonal action
`diagEnd X X = X ⊗ 1 + 1 ⊗ X` (`tensor_Jx`, `tensor_Jy`, `tensor_Jz`, in
`EpsilonEridani.QuantumMechanics.AngularMomentum.AdditionExtensions`), which commutes with the
symmetrizer and the antisymmetrizer of the tensor square of any vector space
(`PhyslibAlpha.Sl2.commute_diagEnd_self_symmetrizer`,
`PhyslibAlpha.Sl2.commute_diagEnd_self_antisymmetrizer`, in
`EpsilonEridani.Mathematics.RepresentationTheory.Sl2.TensorHighestWeightExtensions`); the two
facts are combined into the invariance of both channels in
`EpsilonEridani.QFT.Quarkonium.NRQCD.SpinDecomposition`.

## Implementation notes

The commutation relations are stated for the commutator bracket of `LieRing.ofAssociativeRing` on
`Module.End ℂ ℂ²`, which Mathlib does not make a global instance; they are the bracket in which
PhyslibAlpha states the fields of `PhyslibAlpha.Sl2.AngularMomentumRepresentation`, and a file that
states or rewrites with them must enable it with
`attribute [local instance 100] LieRing.ofAssociativeRing`.

PhyslibAlpha's spin-`n/2` representation `standard n` lives on `StandardSl2Module ℂ n`, which is
`Fin (n + 1) → ℂ`, in the `sl₂` basis `Jz = H / 2`, `J± = E, F`. In the basis `v 0, v 1` of
`standard 1` its components are again `σ1 / 2, σ2 / 2, σ3 / 2`
(`PhyslibAlpha.Sl2.toMatrix'_standard_one_Jx`, `toMatrix'_standard_one_Jy`,
`toMatrix'_standard_one_Jz`, in `PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinHalf`, which
this file extends), so `pauliSpinHalf` is `standard 1` up to that change of carrier: carried to
`ℂ²` by `Matrix.toEuclideanLin`, the matrices of the components of `standard 1` are
`pauliSpinGen 0, pauliSpinGen 1, pauliSpinGen 2` (`toEuclideanLin_toMatrix'_standard_one_Jx`,
`toEuclideanLin_toMatrix'_standard_one_Jy`, `toEuclideanLin_toMatrix'_standard_one_Jz`). The
representation `pauliSpinHalf` is kept on `EuclideanSpace ℂ (Fin 2)` because Physlib's Pauli
matrices act there, through `Matrix.toEuclideanLin`, and because on `(Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)`
the `Pi.addCommMonoid` and `Pi.addCommGroup` instances do not agree syntactically, which keeps the
endomorphisms of the tensor square from being recognised as a ring and blocks the ring lemmas on
its projectors. The
names `pauliSpinHalf` and `pauliSpinGen` record this Pauli-matrix realisation, distinguishing it
from `standard 1` and its components `stdJx`, `stdJy`, `stdJz`.

## Main definitions

All declarations are in the namespace `PhyslibAlpha.Sl2.AngularMomentumRepresentation`, beside the
spin-`n/2` representation `standard n` of PhyslibAlpha.

* `pauliSpinGen i`: the spin operator `pauliMatrix (Sum.inr i) / 2` on `ℂ²`.
* `pauliSpinHalf`: the spin-`1/2` angular momentum representation on `ℂ²`.

## Main results

* `sum_pauliSpinGen_mul_self`: `S₁ S₁ + S₂ S₂ + S₃ S₃ = 3/4` on `ℂ²`.
* `toEuclideanLin_toMatrix'_standard_one_Jx`, `toEuclideanLin_toMatrix'_standard_one_Jy`,
  `toEuclideanLin_toMatrix'_standard_one_Jz`: the components of `standard 1`, carried to `ℂ²`, are
  the spin operators `pauliSpinGen`.
* `lie_pauliSpinGen_zero_one`, `lie_pauliSpinGen_one_two`, `lie_pauliSpinGen_two_zero`: the su(2)
  commutation relations.
* `Jsq_pauliSpinHalf`: `J² = 3/4` for spin `1/2`.
* `Jalong_pauliSpinHalf`, `isSelfAdjoint_Jalong_pauliSpinHalf`: the spin component along a real
  three-vector `b` is `S · b = (σ · b) / 2`, a self-adjoint operator.
* `dot_pauliSpinHalf_pauliSpinHalf`: `S(1) · S(2) = (2 P₁₂ - 1) / 4` on `ℂ² ⊗ ℂ²`.
* `Jsq_tensor_pauliSpinHalf`: the total spin squared of two spin-`1/2` systems is twice the
  symmetrizer of `ℂ² ⊗ ℂ²`.
* `Jalong_tensor_pauliSpinHalf`, `isSelfAdjoint_Jalong_tensor_pauliSpinHalf`: the total spin
  component along `b` of two spin-`1/2` systems is `S · b = (σ(1) · b + σ(2) · b) / 2`, a
  self-adjoint operator.
* `Jsq_tensor_pauliSpinHalf_apply_of_mem_antisymmetricTensors`,
  `Jsq_tensor_pauliSpinHalf_apply_of_mem_symmetricTensors`: the total spin squared is `0` on an
  antisymmetric state and `2` on a symmetric state of `ℂ² ⊗ ℂ²`.
* `Jsq_tensor_pauliSpinHalf_mul_antisymmetrizer`, `Jsq_tensor_pauliSpinHalf_mul_symmetrizer` and
  their right-multiplied forms: the total spin squared is `0` on the antisymmetric and `2` on the
  symmetric part.
* `isSymmetric_dot_pauliSpinHalf_pauliSpinHalf`: the scalar product `S(1) · S(2)` of the two
  spins is a symmetric operator.
* `dot_pauliSpinHalf_pauliSpinHalf_eq_smul_symmetrizer_sub_smul_antisymmetrizer`:
  `S(1) · S(2) = (1/4) Π₁ - (3/4) Π₀` in terms of the symmetrizer `Π₁` and the antisymmetrizer
  `Π₀`.
* `dot_pauliSpinHalf_pauliSpinHalf_mul_antisymmetrizer`,
  `dot_pauliSpinHalf_pauliSpinHalf_mul_symmetrizer`, their right-multiplied forms, and
  `dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_antisymmetricTensors`,
  `dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_symmetricTensors`: the scalar product of the two
  spins is `-3/4` on the antisymmetric and `1/4` on the symmetric part.

## References

* P. A. M. Dirac, *Quantum mechanics of many-electron systems*, Proc. R. Soc. Lond. A 123 (1929)
  714.
-/

public section

open Matrix TensorProduct PauliMatrix

namespace PhyslibAlpha.Sl2.AngularMomentumRepresentation

/-- The spin operator `pauliMatrix (Sum.inr i) / 2` of a spin-`1/2` particle, acting on its spin
space `ℂ²`; `pauliSpinGen 0`, `pauliSpinGen 1`, `pauliSpinGen 2` are `S₁ = σ1 / 2`, `S₂ = σ2 / 2`,
`S₃ = σ3 / 2`. -/
noncomputable def pauliSpinGen (i : Fin 3) : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (2 : ℂ)⁻¹ • toEuclideanLin (pauliMatrix (Sum.inr i))

/-- The defining formula of the spin operator: `pauliSpinGen i = pauliMatrix (Sum.inr i) / 2`. -/
theorem pauliSpinGen_def (i : Fin 3) :
    pauliSpinGen i = (2 : ℂ)⁻¹ • toEuclideanLin (pauliMatrix (Sum.inr i)) :=
  (rfl)

/-- The spin operator applied to a state: `pauliSpinGen i v = pauliMatrix (Sum.inr i) v / 2`. -/
@[simp]
theorem pauliSpinGen_apply (i : Fin 3) (v : EuclideanSpace ℂ (Fin 2)) :
    pauliSpinGen i v = (2 : ℂ)⁻¹ • toEuclideanLin (pauliMatrix (Sum.inr i)) v := by
  simp [pauliSpinGen_def]

/-! ### Comparison with `standard 1` -/

/-- The spin operator `S₁` is the `x`-component of PhyslibAlpha's spin-`1/2` representation
`standard 1`, carried to `ℂ²` through its matrix in the basis `v 0, v 1`. -/
theorem toEuclideanLin_toMatrix'_standard_one_Jx :
    toEuclideanLin (LinearMap.toMatrix' (standard 1).Jx) = pauliSpinGen 0 := by
  rw [Sl2.toMatrix'_standard_one_Jx, map_smul, pauliSpinGen_def, one_div]

/-- The spin operator `S₂` is the `y`-component of PhyslibAlpha's spin-`1/2` representation
`standard 1`, carried to `ℂ²` through its matrix in the basis `v 0, v 1`. -/
theorem toEuclideanLin_toMatrix'_standard_one_Jy :
    toEuclideanLin (LinearMap.toMatrix' (standard 1).Jy) = pauliSpinGen 1 := by
  rw [Sl2.toMatrix'_standard_one_Jy, map_smul, pauliSpinGen_def, one_div]

/-- The spin operator `S₃` is the `z`-component of PhyslibAlpha's spin-`1/2` representation
`standard 1`, carried to `ℂ²` through its matrix in the basis `v 0, v 1`. -/
theorem toEuclideanLin_toMatrix'_standard_one_Jz :
    toEuclideanLin (LinearMap.toMatrix' (standard 1).Jz) = pauliSpinGen 2 := by
  rw [Sl2.toMatrix'_standard_one_Jz, map_smul, pauliSpinGen_def, one_div]

/-- The spin Casimir of a single spin-`1/2` particle:
`S₁ S₁ + S₂ S₂ + S₃ S₃ = s (s + 1) = 3/4`. -/
theorem sum_pauliSpinGen_mul_self :
    ∑ i : Fin 3, pauliSpinGen i * pauliSpinGen i = (3 / 4 : ℂ) • 1 := by
  simp only [pauliSpinGen_def, smul_mul_smul_comm, Module.End.mul_eq_comp, ← toLpLin_mul_same,
    ← Finset.smul_sum, ← map_sum, sum_pauliMatrix_inr_mul_self, map_smul,
    toLpLin_one, ← Module.End.one_eq_id, smul_smul]
  norm_num

/-! ### The su(2) commutation relations -/

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The commutator of two spin operators, from the commutator of the Pauli matrices:
`[σᵢ, σⱼ] = 2 i σₖ` gives `[Sᵢ, Sⱼ] = i Sₖ`. -/
private theorem lie_pauliSpinGen_of_commutator {i j k : Fin 3}
    (h : pauliMatrix (Sum.inr i) * pauliMatrix (Sum.inr j) -
      pauliMatrix (Sum.inr j) * pauliMatrix (Sum.inr i) =
        (2 * Complex.I) • pauliMatrix (Sum.inr k)) :
    ⁅pauliSpinGen i, pauliSpinGen j⁆ = Complex.I • pauliSpinGen k := by
  simp only [LieRing.of_associative_ring_bracket, pauliSpinGen_def, smul_mul_smul_comm, ← smul_sub,
    Module.End.mul_eq_comp, ← toLpLin_mul_same, ← map_sub, h, map_smul, smul_smul]
  congr 1
  ring

/-- The spin operators satisfy `[S₁, S₂] = i S₃`. -/
theorem lie_pauliSpinGen_zero_one : ⁅pauliSpinGen 0, pauliSpinGen 1⁆ = Complex.I • pauliSpinGen 2 :=
  lie_pauliSpinGen_of_commutator σ1_σ2_commutator

/-- The spin operators satisfy `[S₂, S₃] = i S₁`. -/
theorem lie_pauliSpinGen_one_two : ⁅pauliSpinGen 1, pauliSpinGen 2⁆ = Complex.I • pauliSpinGen 0 :=
  lie_pauliSpinGen_of_commutator σ2_σ3_commutator

/-- The spin operators satisfy `[S₃, S₁] = i S₂`. -/
theorem lie_pauliSpinGen_two_zero : ⁅pauliSpinGen 2, pauliSpinGen 0⁆ = Complex.I • pauliSpinGen 1 :=
  lie_pauliSpinGen_of_commutator σ3_σ1_commutator

end Lie

/-- The spin-`1/2` angular momentum representation on `ℂ²`, with components
`Jx, Jy, Jz = pauliSpinGen 0, pauliSpinGen 1, pauliSpinGen 2`, that is `σ1 / 2, σ2 / 2, σ3 / 2`. -/
noncomputable def pauliSpinHalf :
    AngularMomentumRepresentation (EuclideanSpace ℂ (Fin 2)) where
  Jx := pauliSpinGen 0
  Jy := pauliSpinGen 1
  Jz := pauliSpinGen 2
  comm_xy := lie_pauliSpinGen_zero_one
  comm_yz := lie_pauliSpinGen_one_two
  comm_zx := lie_pauliSpinGen_two_zero

/-- The `x`-component of the spin-`1/2` representation is `pauliSpinGen 0`. -/
@[simp] theorem pauliSpinHalf_Jx : pauliSpinHalf.Jx = pauliSpinGen 0 := (rfl)

/-- The `y`-component of the spin-`1/2` representation is `pauliSpinGen 1`. -/
@[simp] theorem pauliSpinHalf_Jy : pauliSpinHalf.Jy = pauliSpinGen 1 := (rfl)

/-- The `z`-component of the spin-`1/2` representation is `pauliSpinGen 2`. -/
@[simp] theorem pauliSpinHalf_Jz : pauliSpinHalf.Jz = pauliSpinGen 2 := (rfl)

/-- The angular momentum squared of spin `1/2`: `J² = s (s + 1) = 3/4`. -/
theorem Jsq_pauliSpinHalf : pauliSpinHalf.Jsq = (3 / 4 : ℂ) • 1 := by
  rw [AngularMomentumRepresentation.Jsq, ← sum_pauliSpinGen_mul_self,
    Fin.sum_univ_three, pauliSpinHalf_Jx, pauliSpinHalf_Jy, pauliSpinHalf_Jz]

/-- The spin component of a spin-`1/2` particle along a real three-vector `b`:
`S · b = (σ · b) / 2`. -/
@[simp]
theorem Jalong_pauliSpinHalf (b : Fin 3 → ℝ) :
    pauliSpinHalf.Jalong b = (2 : ℂ)⁻¹ • toEuclideanLin (vectorMatrix b) := by
  simp only [Jalong_def, pauliSpinHalf_Jx, pauliSpinHalf_Jy, pauliSpinHalf_Jz, pauliSpinGen_def,
    vectorMatrix, Fin.sum_univ_three, map_add, map_smul]
  module

/-- The spin component `S · b` of a spin-`1/2` particle along a real three-vector `b` is
self-adjoint. -/
theorem isSelfAdjoint_Jalong_pauliSpinHalf (b : Fin 3 → ℝ) :
    IsSelfAdjoint (pauliSpinHalf.Jalong b) := by
  rw [Jalong_pauliSpinHalf]
  exact .smul (by simp [IsSelfAdjoint]) (isSelfAdjoint_toEuclideanLin_vectorMatrix b)

/-- The scalar product of the spins of two spin-`1/2` systems, through the exchange identity:
`S(1) · S(2) = (σ(1) · σ(2)) / 4 = (2 P₁₂ - 1) / 4`. -/
theorem dot_pauliSpinHalf_pauliSpinHalf :
    AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf =
      (4 : ℂ)⁻¹ • ((2 : ℂ) • (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2))).toLinearMap - 1) := by
  rw [← sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr]
  simp only [AngularMomentumRepresentation.dot, Fin.sum_univ_three, pauliSpinHalf_Jx,
    pauliSpinHalf_Jy, pauliSpinHalf_Jz, pauliSpinGen_def, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, smul_smul]
  module

/-- The scalar product `S(1) · S(2)` of the spins of two spin-`1/2` systems is a symmetric
operator on `ℂ² ⊗ ℂ²`, by the exchange identity `S(1) · S(2) = (2 P₁₂ - 1) / 4` and the symmetry
of the exchange `P₁₂` (`TensorProduct.isSymmetric_comm`). -/
theorem isSymmetric_dot_pauliSpinHalf_pauliSpinHalf :
    (AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf).IsSymmetric := by
  rw [dot_pauliSpinHalf_pauliSpinHalf]
  exact (((TensorProduct.isSymmetric_comm ℂ _).smul (Complex.conj_ofNat 2)).sub .one).smul
    (by rw [map_inv₀, Complex.conj_ofNat])

/-! ### Two spin-`1/2` systems -/

/-- The total spin squared `S² = Σᵢ Sᵢ Sᵢ` of two spin-`1/2` systems is twice the symmetrizer of
`ℂ² ⊗ ℂ²`: `S² = 1 + P₁₂ = 2 • symmetrizer`, where `P₁₂` exchanges the two spins. -/
theorem Jsq_tensor_pauliSpinHalf :
    (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq =
      (2 : ℂ) • TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [AngularMomentumRepresentation.Jsq_tensor, Jsq_pauliSpinHalf, dot_pauliSpinHalf_pauliSpinHalf,
    TensorProduct.symmetrizer_def]
  simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, Module.End.one_eq_id,
    LinearMap.rTensor_id, LinearMap.lTensor_id, invOf_eq_inv]
  module

/-- The total spin component along a real three-vector `b` of two spin-`1/2` systems, in terms of
their Pauli matrices: `S · b = (σ(1) · b + σ(2) · b) / 2`. -/
theorem Jalong_tensor_pauliSpinHalf (b : Fin 3 → ℝ) :
    (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jalong b =
      (2 : ℂ)⁻¹ • ((toEuclideanLin (vectorMatrix b)).rTensor (EuclideanSpace ℂ (Fin 2)) +
        (toEuclideanLin (vectorMatrix b)).lTensor (EuclideanSpace ℂ (Fin 2))) := by
  rw [tensor_Jalong, Jalong_pauliSpinHalf, diagEnd_smul, diagEnd_eq_rTensor_add_lTensor]

/-- The total spin component `S · b` of two spin-`1/2` systems along a real three-vector `b` is
self-adjoint. -/
theorem isSelfAdjoint_Jalong_tensor_pauliSpinHalf (b : Fin 3 → ℝ) :
    IsSelfAdjoint
      ((AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jalong b) := by
  have h := LinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_Jalong_pauliSpinHalf b)
  rw [LinearMap.isSelfAdjoint_iff', tensor_Jalong, diagEnd_eq_rTensor_add_lTensor, map_add,
    LinearMap.adjoint_rTensor, LinearMap.adjoint_lTensor, h]

/-- The total spin squared of two spin-`1/2` systems vanishes on an antisymmetric state, which lies
in the singlet channel: `S² x = 0`. -/
theorem Jsq_tensor_pauliSpinHalf_apply_of_mem_antisymmetricTensors
    {x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ TauCeti.antisymmetricTensors ℂ (EuclideanSpace ℂ (Fin 2))) :
    (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq x = 0 := by
  rw [← (antisymmetrizer_apply_eq_self_iff x).mpr hx, ← mul_apply_eq_comp,
    Jsq_tensor_pauliSpinHalf, smul_mul_assoc, symmetrizer_mul_antisymmetrizer, smul_zero,
    LinearMap.zero_apply]

/-- The total spin squared of two spin-`1/2` systems takes the value `2` on a symmetric state,
which lies in the triplet channel: `S² x = 2 x`. -/
theorem Jsq_tensor_pauliSpinHalf_apply_of_mem_symmetricTensors
    {x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ (Fin 2))) :
    (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq x = (2 : ℂ) • x := by
  rw [← (symmetrizer_apply_eq_self_iff x).mpr hx, ← mul_apply_eq_comp,
    Jsq_tensor_pauliSpinHalf, smul_mul_assoc, symmetrizer_mul_self, LinearMap.smul_apply]

/-- The total spin squared of two spin-`1/2` systems vanishes on the antisymmetric part, the
singlet channel: `S (S + 1) = 0` for `S = 0`. -/
@[simp]
theorem Jsq_tensor_pauliSpinHalf_mul_antisymmetrizer :
    (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq *
      TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) = 0 := by
  rw [Jsq_tensor_pauliSpinHalf, smul_mul_assoc, symmetrizer_mul_antisymmetrizer, smul_zero]

/-- The total spin squared of two spin-`1/2` systems takes the value `2` on the symmetric part,
the triplet channel: `S (S + 1) = 2` for `S = 1`. -/
@[simp]
theorem Jsq_tensor_pauliSpinHalf_mul_symmetrizer :
    (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq *
      TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) =
        (2 : ℂ) • TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [Jsq_tensor_pauliSpinHalf, smul_mul_assoc, symmetrizer_mul_self]

/-- The total spin squared of two spin-`1/2` systems vanishes on the antisymmetric part,
multiplying from the right. -/
@[simp]
theorem antisymmetrizer_mul_Jsq_tensor_pauliSpinHalf :
    TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) *
      (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq = 0 := by
  rw [Jsq_tensor_pauliSpinHalf, mul_smul_comm, antisymmetrizer_mul_symmetrizer, smul_zero]

/-- The total spin squared of two spin-`1/2` systems takes the value `2` on the symmetric part,
multiplying from the right. -/
@[simp]
theorem symmetrizer_mul_Jsq_tensor_pauliSpinHalf :
    TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) *
      (AngularMomentumRepresentation.tensor pauliSpinHalf pauliSpinHalf).Jsq =
        (2 : ℂ) • TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [Jsq_tensor_pauliSpinHalf, mul_smul_comm, symmetrizer_mul_self]

/-! ### The scalar product of two spins on the spin channels -/

/-- The scalar product of the spins of two spin-`1/2` systems in terms of the projectors onto the
spin channels: `S(1) · S(2) = (1/4) Π₁ - (3/4) Π₀`, where the symmetrizer `Π₁` projects onto the
spin triplet and the antisymmetrizer `Π₀` onto the spin singlet of `ℂ² ⊗ ℂ²`. -/
theorem dot_pauliSpinHalf_pauliSpinHalf_eq_smul_symmetrizer_sub_smul_antisymmetrizer :
    AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf =
      (1 / 4 : ℂ) • TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) -
        (3 / 4 : ℂ) • TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [dot_pauliSpinHalf_pauliSpinHalf, comm_eq_symmetrizer_sub_antisymmetrizer,
    ← symmetrizer_add_antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2))]
  module

/-- The scalar product of the spins of two spin-`1/2` systems takes the value `-3/4` on the
antisymmetric part, the singlet channel: `S(1) · S(2) Π₀ = -(3/4) Π₀`. -/
@[simp]
theorem dot_pauliSpinHalf_pauliSpinHalf_mul_antisymmetrizer :
    AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf *
      TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) =
        (-3 / 4 : ℂ) • TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  simp only [dot_pauliSpinHalf_pauliSpinHalf_eq_smul_symmetrizer_sub_smul_antisymmetrizer,
    sub_mul, smul_mul_assoc, symmetrizer_mul_antisymmetrizer, antisymmetrizer_mul_self]
  module

/-- The scalar product of the spins of two spin-`1/2` systems takes the value `1/4` on the
symmetric part, the triplet channel: `S(1) · S(2) Π₁ = (1/4) Π₁`. -/
@[simp]
theorem dot_pauliSpinHalf_pauliSpinHalf_mul_symmetrizer :
    AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf *
      TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) =
        (1 / 4 : ℂ) • TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  simp only [dot_pauliSpinHalf_pauliSpinHalf_eq_smul_symmetrizer_sub_smul_antisymmetrizer,
    sub_mul, smul_mul_assoc, symmetrizer_mul_self, antisymmetrizer_mul_symmetrizer]
  module

/-- The scalar product of the spins of two spin-`1/2` systems takes the value `-3/4` on the
antisymmetric part, multiplying from the right. -/
@[simp]
theorem antisymmetrizer_mul_dot_pauliSpinHalf_pauliSpinHalf :
    TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) *
      AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf =
        (-3 / 4 : ℂ) • TensorProduct.antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  simp only [dot_pauliSpinHalf_pauliSpinHalf_eq_smul_symmetrizer_sub_smul_antisymmetrizer,
    mul_sub, mul_smul_comm, antisymmetrizer_mul_symmetrizer, antisymmetrizer_mul_self]
  module

/-- The scalar product of the spins of two spin-`1/2` systems takes the value `1/4` on the
symmetric part, multiplying from the right. -/
@[simp]
theorem symmetrizer_mul_dot_pauliSpinHalf_pauliSpinHalf :
    TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) *
      AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf =
        (1 / 4 : ℂ) • TensorProduct.symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := by
  simp only [dot_pauliSpinHalf_pauliSpinHalf_eq_smul_symmetrizer_sub_smul_antisymmetrizer,
    mul_sub, mul_smul_comm, symmetrizer_mul_self, symmetrizer_mul_antisymmetrizer]
  module

/-- The scalar product of the spins of two spin-`1/2` systems takes the value `-3/4` on an
antisymmetric state, which lies in the singlet channel: `S(1) · S(2) x = -(3/4) x`. -/
theorem dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_antisymmetricTensors
    {x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ TauCeti.antisymmetricTensors ℂ (EuclideanSpace ℂ (Fin 2))) :
    AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf x = (-3 / 4 : ℂ) • x := by
  rw [← (antisymmetrizer_apply_eq_self_iff x).mpr hx, ← mul_apply_eq_comp,
    dot_pauliSpinHalf_pauliSpinHalf_mul_antisymmetrizer, LinearMap.smul_apply]

/-- The scalar product of the spins of two spin-`1/2` systems takes the value `1/4` on a
symmetric state, which lies in the triplet channel: `S(1) · S(2) x = (1/4) x`. -/
theorem dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_symmetricTensors
    {x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ (Fin 2))) :
    AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf x = (1 / 4 : ℂ) • x := by
  rw [← (symmetrizer_apply_eq_self_iff x).mpr hx, ← mul_apply_eq_comp,
    dot_pauliSpinHalf_pauliSpinHalf_mul_symmetrizer, LinearMap.smul_apply]

end PhyslibAlpha.Sl2.AngularMomentumRepresentation
