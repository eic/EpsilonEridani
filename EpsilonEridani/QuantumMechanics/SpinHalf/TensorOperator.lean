/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.HalfExtensions
public import EpsilonEridani.QuantumMechanics.AngularMomentum.Orbital
public import EpsilonEridani.QuantumMechanics.AngularMomentum.Quadrupole
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.CrossProduct
public import EpsilonEridani.Mathematics.Analysis.MvPolynomial.SphereExtensions
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import EpsilonEridani.Relativity.PauliMatrices.SelfAdjointExtensions
import EpsilonEridani.Mathematics.InnerProductSpace.PiL2
import EpsilonEridani.Mathematics.Analysis.Normed.Lp.Matrix
import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.CompCLMExtensions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The tensor operator of two spin-`1/2` particles

The tensor force between two spin-`1/2` particles is carried by the operator

`S₁₂(r̂) = 3 (σ(1) · r̂) (σ(2) · r̂) - σ(1) · σ(2)`

on the spin space `ℂ² ⊗ ℂ²` of the pair, where `r̂` is the unit vector along the relative position
and `σ(1)`, `σ(2)` are the Pauli matrices of the two particles. It is the contraction of the
traceless symmetric rank-two tensor `3 r̂ᵢ r̂ⱼ - δᵢⱼ` with the spin tensor `σᵢ(1) σⱼ(2)`. Between
two nucleons it is the operator that couples the `³S₁` and `³D₁` channels of the deuteron; between
a heavy quark and antiquark it is the tensor term of the spin-dependent quarkonium potential.

This file defines `tensorForceOperatorAt a`, for an arbitrary real three-vector `a`, as the
homogeneous quadratic form `3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)`, so that
`tensorForceOperatorAt r̂` is `S₁₂(r̂)` for a unit vector `r̂` and
`tensorForceOperatorAt (c • a) = c² • tensorForceOperatorAt a` (`tensorForceOperatorAt_smul`): the
operator depends on `a` only through its direction, up to the factor `|a|²`, and is even,
`S₁₂(-a) = S₁₂(a)` (`tensorForceOperatorAt_neg`). For a unit vector `r̂` it is the value at the
direction `r̂` of the tensor operator on the orbital-spin space, `tensorForceOperator`, which
multiplies a spin-valued wave function `ψ : ℝ³ → ℂ² ⊗ ℂ²` of the relative position `r` by
`S₁₂(r / |r|)`. The spin operators `σ · a`
are Physlib's `PauliMatrix.vectorMatrix a`, acting on `ℂ² = EuclideanSpace ℂ (Fin 2)` through
`Matrix.toEuclideanLin` as in `EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.HalfExtensions`.
The name refers to the tensor force: `S₁₂(a)` is a single operator on the spin space, not a
spherical tensor operator in the sense of the Wigner–Eckart theorem
(`PhyslibAlpha.Sl2.IsTensorOperator`).

The results are the spin-space properties of the tensor operator:

* it is the traceless symmetric contraction `Σᵢⱼ (3 aᵢ aⱼ - (a · a) δᵢⱼ) σᵢ ⊗ σⱼ`
  (`tensorForceOperatorAt_eq_sum`), it is self-adjoint (`isSelfAdjoint_tensorForceOperatorAt`) and
  traceless (`trace_tensorForceOperatorAt`), and it is symmetric under the exchange `P₁₂` of the
  two particles (`commute_tensorForceOperatorAt_comm`);
* it annihilates the spin singlet and preserves the spin triplet: its products with the
  antisymmetrizer of `ℂ² ⊗ ℂ²` vanish (`tensorForceOperatorAt_mul_antisymmetrizer`,
  `antisymmetrizer_mul_tensorForceOperatorAt`), and it is unchanged by the symmetrizer
  (`tensorForceOperatorAt_mul_symmetrizer`, `symmetrizer_mul_tensorForceOperatorAt`), so `S₁₂ χ`
  lies in the triplet for every `χ` (`tensorForceOperatorAt_apply_mem_symmetricTensors`). So the
  tensor force acts only between particles of total spin one;
* in terms of the total spin `S` of the pair, the angular momentum of
  `tensor pauliSpinHalf pauliSpinHalf`, and its component `S · a` along `a`
  (`PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong`),
  `S₁₂ = 2 (3 (S · a)² - (a · a) S²)` (`tensorForceOperatorAt_eq_Jalong_tensor_pauliSpinHalf`),
  that is, six times the quadrupole tensor `Q_S(a, a) = (S · a)² - (a · a) S² / 3` of the total
  spin (`tensorForceOperatorAt_eq_smul_quadrupole`,
  `PhyslibAlpha.Sl2.AngularMomentumRepresentation.quadrupole`);
* it satisfies `S₁₂² = -2 (a · a) S₁₂ + 8 (a · a)² Π₁`, where `Π₁` is the projector onto the
  spin triplet (`tensorForceOperatorAt_mul_self`). For a unit vector its eigenvalues on the
  triplet are therefore among the roots `2` and `-4` of `x² + 2 x - 8`.

On the unit sphere the tensor operator averages to zero, and it has the orbital character of
degree two:

* every matrix element `⟪χ', S₁₂(r) χ⟫` is a harmonic homogeneous polynomial of degree two in `r`
  (`exists_mem_harmonicSubmodule_eval_eq_inner_tensorForceOperatorAt_apply`), so on the unit
  sphere the matrix elements of `S₁₂(n)` are spherical harmonics of degree two;
* hence `∫_{S²} S₁₂(n) χ dσ(n) = 0` for the sphere measure `σ = μ.toSphere` of an additive Haar
  measure (`integral_toSphere_tensorForceOperatorAt_apply_eq_zero`), and, for `χ` in the spin
  triplet, where `S₁₂(n)² = 8 - 2 S₁₂(n)` at a unit vector `n`
  (`tensorForceOperatorAt_tensorForceOperatorAt_apply`),
  `∫_{S²} ⟪S₁₂(n) χ', S₁₂(n) χ⟫ dσ(n) = 8 |S²| ⟪χ', χ⟫`
  (`integral_toSphere_inner_tensorForceOperatorAt_apply_tensorForceOperatorAt_apply`).

The tensor operator does not commute with the total spin: rotating the spins alone about an axis
`b` changes it, `[S · b, S₁₂(a)] = 3 i ((σ · (b × a)) ⊗ (σ · a) + (σ · a) ⊗ (σ · (b × a)))`
(`Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_commutator`), which is nonzero in general
(`exists_not_commute_Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt`). The change is exactly
the one produced by rotating the vector `a` instead:
`S₁₂(a + t (b × a)) = S₁₂(a) - i t [S · b, S₁₂(a)] + t² S₁₂(b × a)`
(`tensorForceOperatorAt_add_smul_cross`), and `a + t (b × a)` is `a` rotated about the axis of
`b` by the angle `t |b|` to first order (by the angle `t` when `b` is a unit vector). Since the
orbital angular momentum `L · b` acts on a function of the relative position as the generator of
that rotation, this is the spin-space content of the statement that `S₁₂` commutes with the total
angular momentum `J = L + S` but with neither `L` nor `S` alone.
The tensor operator does commute with the spin component along its own axis
(`commute_Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_self`).

On the orbital-spin space, with the orbital angular momentum
`(L · b) ψ (r) = -i (b × r) · ∇ψ (r)` and the total angular momentum `J · b = L · b + S · b` of
`EpsilonEridani.QuantumMechanics.AngularMomentum.Orbital`, these two changes cancel:

* the orbital angular momentum of the operator field `r ↦ S₁₂(r) = |r|² S₁₂(r̂)` is
  `-[S · b, S₁₂(r)]` (`orbitalAngularMomentumAlong_toContinuousLinearMap_tensorForceOperatorAt`), so
  by `totalAngularMomentumAlong_clm_apply_of_orbitalAngularMomentumAlong_eq` the quadratic tensor
  operator commutes with `J · b` at every point at which the wave function is differentiable
  (`totalAngularMomentumAlong_tensorForceOperatorAt_apply`);
* the tensor operator `S₁₂(r̂)`, which is `|r|⁻²` times it
  (`tensorForceOperator_apply_eq_inv_norm_sq_smul`), keeps a wave function differentiable at every
  point `r ≠ 0` at which it is differentiable (`differentiableAt_tensorForceOperator`), and there
  it commutes with `J · b` (`totalAngularMomentumAlong_tensorForceOperator`), multiplication by a
  radial function commuting with `J`. At the origin the direction `r̂` is undefined and `S₁₂ ψ` is
  in general not differentiable, so the commutation is stated on the punctured space;
* it does not commute with `L · b`: already on a smooth compactly supported wave function vanishing
  near the origin, whose image under `S₁₂` is differentiable everywhere, the two orders differ
  (`exists_orbitalAngularMomentumAlong_tensorForceOperator_ne`), so the tensor force does not
  conserve the orbital angular momentum, while it conserves the total angular momentum.

## Main definitions

* `EpsilonEridani.QuantumMechanics.SpinHalf.tensorForceOperatorAt a`: the tensor operator
  `3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)` at the vector `a`, on the spin space `ℂ² ⊗ ℂ²`.
* `EpsilonEridani.QuantumMechanics.SpinHalf.tensorForceOperator`: the tensor operator `S₁₂(r̂)`
  on the wave functions `ℝ³ → ℂ² ⊗ ℂ²` of the relative position.

## References

* A. Bohr and B. R. Mottelson, *Nuclear Structure*, vol. I, Benjamin (1969), Section 2-5.
* J. M. Blatt and V. F. Weisskopf, *Theoretical Nuclear Physics*, Wiley (1952), Chapter II.
-/

public section

open Matrix TensorProduct PauliMatrix PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation
open scoped ContDiff

namespace EpsilonEridani.QuantumMechanics.SpinHalf

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

local notation "P₁₂" => LinearEquiv.toLinearMap (TensorProduct.comm ℂ ℂ² ℂ²)

/-! ### The tensor operator -/

/-- The tensor operator `S₁₂ = 3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)` of two spin-`1/2`
particles at a real three-vector `a`, on their spin space `ℂ² ⊗ ℂ²`. For a unit vector `a = r̂`
along the relative position this is the operator `S₁₂(r̂)` of the tensor force; in general it is
`|a|² S₁₂(a / |a|)`. -/
noncomputable def tensorForceOperatorAt (a : Fin 3 → ℝ) : Module.End ℂ (ℂ² ⊗[ℂ] ℂ²) :=
  (3 : ℂ) • map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) -
    ((a ⬝ᵥ a : ℝ) : ℂ) • ∑ i : Fin 3, map (toEuclideanLin (pauliMatrix (Sum.inr i)))
      (toEuclideanLin (pauliMatrix (Sum.inr i)))

/-- The defining formula `S₁₂ = 3 (σ(1) · a) (σ(2) · a) - (a · a) σ(1) · σ(2)`. -/
theorem tensorForceOperatorAt_def (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a =
      (3 : ℂ) • map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) -
        ((a ⬝ᵥ a : ℝ) : ℂ) • ∑ i : Fin 3, map (toEuclideanLin (pauliMatrix (Sum.inr i)))
          (toEuclideanLin (pauliMatrix (Sum.inr i))) :=
  (rfl)

/-- The tensor operator in terms of the exchange `P₁₂` of the two spins, through
`σ(1) · σ(2) = 2 P₁₂ - 1`: `S₁₂ = 3 (σ(1) · a) (σ(2) · a) - (a · a) (2 P₁₂ - 1)`. -/
theorem tensorForceOperatorAt_eq_map_sub_smul_comm (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a =
      (3 : ℂ) • map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) -
        ((a ⬝ᵥ a : ℝ) : ℂ) • ((2 : ℂ) • P₁₂ - 1) := by
  rw [tensorForceOperatorAt_def, sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr]

/-- The tensor operator is the contraction of the traceless symmetric tensor
`3 aᵢ aⱼ - (a · a) δᵢⱼ` with the spin tensor `σᵢ(1) σⱼ(2)`. -/
theorem tensorForceOperatorAt_eq_sum (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a = ∑ i : Fin 3, ∑ j : Fin 3,
      ((3 * a i * a j - if i = j then a ⬝ᵥ a else 0 : ℝ) : ℂ) •
        map (toEuclideanLin (pauliMatrix (Sum.inr i)))
          (toEuclideanLin (pauliMatrix (Sum.inr j))) := by
  simp only [tensorForceOperatorAt_def, vectorMatrix, Fin.sum_univ_three, map_add, map_smul,
    map_add_left, map_add_right, map_smul_left, map_smul_right]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, sub_zero]
  module

/-- The tensor operator is homogeneous of degree two: `S₁₂(c a) = c² S₁₂(a)`. In particular it
depends on `a` only through its direction, up to the factor `|a|²`. -/
@[simp]
theorem tensorForceOperatorAt_smul (c : ℝ) (a : Fin 3 → ℝ) :
    tensorForceOperatorAt (c • a) = ((c : ℂ) ^ 2) • tensorForceOperatorAt a := by
  simp only [tensorForceOperatorAt_def, vectorMatrix_smul, map_smul, map_smul_left, map_smul_right,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
  module

/-- The tensor operator is even in its vector: `S₁₂(-a) = S₁₂(a)`, the parity invariance of the
tensor force. -/
@[simp]
theorem tensorForceOperatorAt_neg (a : Fin 3 → ℝ) :
    tensorForceOperatorAt (-a) = tensorForceOperatorAt a := by
  rw [← neg_one_smul ℝ a, tensorForceOperatorAt_smul]
  simp

/-- The tensor operator at the zero vector vanishes. -/
@[simp]
theorem tensorForceOperatorAt_zero : tensorForceOperatorAt 0 = 0 := by
  simp [tensorForceOperatorAt_def]

/-- The tensor operator is self-adjoint. -/
theorem isSelfAdjoint_tensorForceOperatorAt (a : Fin 3 → ℝ) :
    IsSelfAdjoint (tensorForceOperatorAt a) := by
  have hσ := LinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_toEuclideanLin_vectorMatrix a)
  have hi (i : Fin 3) := LinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_toEuclideanLin_pauliMatrix (Sum.inr i))
  rw [LinearMap.isSelfAdjoint_iff', tensorForceOperatorAt_def, map_sub, map_smulₛₗ, map_smulₛₗ,
    map_sum]
  simp only [TensorProduct.adjoint_map, hσ, hi, Complex.conj_ofReal, map_ofNat]

/-- The tensor operator is traceless. -/
@[simp]
theorem trace_tensorForceOperatorAt (a : Fin 3 → ℝ) :
    LinearMap.trace ℂ (ℂ² ⊗[ℂ] ℂ²) (tensorForceOperatorAt a) = 0 := by
  norm_num [tensorForceOperatorAt_eq_map_sub_smul_comm, LinearMap.trace_tensorProduct', trace_comm,
    finrank_euclideanSpace, Module.finrank_tensorProduct, LinearMap.trace_toLpLin,
    trace_vectorMatrix]

/-! ### Exchange symmetry and the spin singlet and triplet -/

/-- The tensor operator is symmetric under the exchange of the two particles: it commutes with
`P₁₂`. -/
theorem commute_tensorForceOperatorAt_comm (a : Fin 3 → ℝ) :
    Commute (tensorForceOperatorAt a) P₁₂ := by
  rw [tensorForceOperatorAt_eq_map_sub_smul_comm]
  exact ((commute_map_self_comm _).smul_left _).sub_left
    ((((Commute.refl _).smul_left _).sub_left (Commute.one_left _)).smul_left _)

/-- The tensor operator annihilates the spin singlet: `S₁₂ A = 0` for the antisymmetrizer `A` of
`ℂ² ⊗ ℂ²`. -/
@[simp]
theorem tensorForceOperatorAt_mul_antisymmetrizer (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a * antisymmetrizer ℂ ℂ² = 0 := by
  have h := tensorProductMap_toEuclideanLin_vectorMatrix_mul_one_sub_comm a
  rw [tensorForceOperatorAt_eq_map_sub_smul_comm, antisymmetrizer_def, mul_smul_comm, sub_mul,
    smul_mul_assoc, h]
  simp only [smul_mul_assoc, sub_mul, mul_sub, mul_one, one_mul, comm_mul_comm]
  module

/-- The spin singlet is orthogonal to the range of the tensor operator: `A S₁₂ = 0` for the
antisymmetrizer `A` of `ℂ² ⊗ ℂ²`. -/
@[simp]
theorem antisymmetrizer_mul_tensorForceOperatorAt (a : Fin 3 → ℝ) :
    antisymmetrizer ℂ ℂ² * tensorForceOperatorAt a = 0 := by
  rw [← (commute_antisymmetrizer_of_commute_comm (commute_tensorForceOperatorAt_comm a)).eq,
    tensorForceOperatorAt_mul_antisymmetrizer]

/-- The tensor operator sees only the spin-triplet component of a state: `S₁₂ Π₁ = S₁₂` for the
symmetrizer `Π₁` of `ℂ² ⊗ ℂ²`, so `S₁₂` factors through `Π₁`. -/
@[simp]
theorem tensorForceOperatorAt_mul_symmetrizer (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a * symmetrizer ℂ ℂ² = tensorForceOperatorAt a := by
  rw [symmetrizer_eq_one_sub_antisymmetrizer, mul_sub, tensorForceOperatorAt_mul_antisymmetrizer,
    mul_one, sub_zero]

/-- The range of the tensor operator lies in the spin triplet: `Π₁ S₁₂ = S₁₂` for the
symmetrizer `Π₁` of `ℂ² ⊗ ℂ²`. -/
@[simp]
theorem symmetrizer_mul_tensorForceOperatorAt (a : Fin 3 → ℝ) :
    symmetrizer ℂ ℂ² * tensorForceOperatorAt a = tensorForceOperatorAt a := by
  rw [symmetrizer_eq_one_sub_antisymmetrizer, sub_mul, antisymmetrizer_mul_tensorForceOperatorAt,
    one_mul, sub_zero]

/-- The tensor operator takes values in the spin triplet: `S₁₂(a) χ` is a symmetric tensor for
every spin state `χ`. -/
theorem tensorForceOperatorAt_apply_mem_symmetricTensors (a : Fin 3 → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tensorForceOperatorAt a χ ∈ TauCeti.symmetricTensors ℂ ℂ² := by
  rw [← symmetrizer_apply_eq_self_iff, ← mul_apply_eq_comp, symmetrizer_mul_tensorForceOperatorAt]

/-- The square of the tensor operator: `S₁₂² = -2 (a · a) S₁₂ + 8 (a · a)² Π₁`, where `Π₁` is
the symmetrizer of `ℂ² ⊗ ℂ²`, the projector onto the spin triplet. For a unit vector `a` this is
`S₁₂² = 6 + 2 σ(1) · σ(2) - 2 S₁₂`, and on the triplet `S₁₂² + 2 S₁₂ - 8 = 0`. -/
theorem tensorForceOperatorAt_mul_self (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a * tensorForceOperatorAt a =
      -(2 * ((a ⬝ᵥ a : ℝ) : ℂ)) • tensorForceOperatorAt a +
        (8 * ((a ⬝ᵥ a : ℝ) : ℂ) ^ 2) • symmetrizer ℂ ℂ² := by
  rw [tensorForceOperatorAt_eq_map_sub_smul_comm, symmetrizer_def]
  set B := map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a))
  have hBP : B * P₁₂ = B + ((a ⬝ᵥ a : ℝ) : ℂ) • (1 - P₁₂) := by
    have h := tensorProductMap_toEuclideanLin_vectorMatrix_mul_one_sub_comm a
    rw [mul_sub, mul_one] at h
    linear_combination (norm := module) -h
  have hPB : P₁₂ * B = B * P₁₂ := (commute_map_self_comm _).eq.symm
  have hBB : B * B = _ := tensorProductMap_toEuclideanLin_vectorMatrix_mul_self a a
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
    hPB, hBP, hBB, comm_mul_comm, invOf_eq_inv]
  module

/-- On the spin triplet the tensor operator satisfies
`S₁₂(a)² χ = 8 (a · a)² χ - 2 (a · a) S₁₂(a) χ`. For a unit vector `a` this is
`S₁₂(a)² χ = 8 χ - 2 S₁₂(a) χ`, so the eigenvalues there lie among the roots `2` and `-4` of
`x² + 2 x - 8`. -/
theorem tensorForceOperatorAt_tensorForceOperatorAt_apply (a : Fin 3 → ℝ) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    tensorForceOperatorAt a (tensorForceOperatorAt a χ) =
      (8 * ((a ⬝ᵥ a : ℝ) : ℂ) ^ 2) • χ - (2 * ((a ⬝ᵥ a : ℝ) : ℂ)) • tensorForceOperatorAt a χ := by
  rw [← mul_apply_eq_comp, tensorForceOperatorAt_mul_self, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, (symmetrizer_apply_eq_self_iff χ).2 hχ]
  module

/-- On the spin triplet the tensor operator at a unit vector `n` satisfies
`S₁₂(n)² χ = 8 χ - 2 S₁₂(n) χ`: the case `n · n = 1` of
`tensorForceOperatorAt_tensorForceOperatorAt_apply`. -/
theorem tensorForceOperatorAt_tensorForceOperatorAt_apply_of_norm_eq_one
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    tensorForceOperatorAt n.ofLp (tensorForceOperatorAt n.ofLp χ) =
      (8 : ℂ) • χ - (2 : ℂ) • tensorForceOperatorAt n.ofLp χ := by
  have h1 : n.ofLp ⬝ᵥ n.ofLp = 1 := by
    simpa [hn] using EuclideanSpace.star_dotProduct_self_eq_norm_sq (𝕜 := ℝ) n
  rw [tensorForceOperatorAt_tensorForceOperatorAt_apply _ hχ, h1]
  simp

/-! ### The total spin -/

/-- The tensor operator in terms of the total spin `S` of the pair, the angular momentum of
`tensor pauliSpinHalf pauliSpinHalf`: `S₁₂ = 2 (3 (S · a)² - (a · a) S²)`. -/
theorem tensorForceOperatorAt_eq_Jalong_tensor_pauliSpinHalf (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a = (6 : ℂ) • ((tensor pauliSpinHalf pauliSpinHalf).Jalong a *
        (tensor pauliSpinHalf pauliSpinHalf).Jalong a) -
      (2 * ((a ⬝ᵥ a : ℝ) : ℂ)) • (tensor pauliSpinHalf pauliSpinHalf).Jsq := by
  rw [Jalong_tensor_pauliSpinHalf, Jsq_tensor_pauliSpinHalf, symmetrizer_def,
    tensorForceOperatorAt_eq_map_sub_smul_comm]
  have hrr := rTensor_toEuclideanLin_vectorMatrix_mul_self ℂ² a
  have hll := lTensor_toEuclideanLin_vectorMatrix_mul_self ℂ² a
  set Y := toEuclideanLin (vectorMatrix a)
  have hrl : Y.rTensor ℂ² * Y.lTensor ℂ² = map Y Y := by
    rw [Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor]
  have hlr : Y.lTensor ℂ² * Y.rTensor ℂ² = map Y Y := by
    rw [Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor]
  simp only [smul_mul_smul_comm, add_mul, mul_add, hrr, hll, hrl, hlr, invOf_eq_inv]
  module

/-- The tensor operator is six times the quadrupole tensor of the total spin `S` of the pair:
`S₁₂(a) = 6 Q_S(a, a) = 6 ((S · a)² - (a · a) S² / 3)`. -/
theorem tensorForceOperatorAt_eq_smul_quadrupole (a : Fin 3 → ℝ) :
    tensorForceOperatorAt a = (6 : ℂ) • (tensor pauliSpinHalf pauliSpinHalf).quadrupole a a := by
  rw [tensorForceOperatorAt_eq_Jalong_tensor_pauliSpinHalf, quadrupole_self, smul_sub, smul_smul]
  ring_nf

/-- The commutator of the total spin along `b` with the tensor operator:
`[S · b, S₁₂(a)] = 3 i ((σ · (b × a)) ⊗ (σ · a) + (σ · a) ⊗ (σ · (b × a)))`. -/
theorem Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_commutator (a b : Fin 3 → ℝ) :
    (tensor pauliSpinHalf pauliSpinHalf).Jalong b * tensorForceOperatorAt a -
        tensorForceOperatorAt a * (tensor pauliSpinHalf pauliSpinHalf).Jalong b =
      (3 * Complex.I) • (map (toEuclideanLin (vectorMatrix (b ⨯₃ a)))
          (toEuclideanLin (vectorMatrix a)) +
        map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix (b ⨯₃ a)))) := by
  rw [Jalong_tensor_pauliSpinHalf, tensorForceOperatorAt_eq_map_sub_smul_comm]
  set X := toEuclideanLin (vectorMatrix b)
  set Y := toEuclideanLin (vectorMatrix a)
  set Z := toEuclideanLin (vectorMatrix (b ⨯₃ a))
  have hc : X * Y = Y * X + (2 * Complex.I) • Z := by
    rw [← sub_eq_iff_eq_add']
    exact toEuclideanLin_vectorMatrix_commutator b a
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

/-- The tensor operator at `a` commutes with the total spin along the same vector `a`:
`[S · a, S₁₂(a)] = 0`. -/
theorem commute_Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_self (a : Fin 3 → ℝ) :
    Commute ((tensor pauliSpinHalf pauliSpinHalf).Jalong a) (tensorForceOperatorAt a) := by
  simpa [commute_iff_eq, cross_self, sub_eq_zero] using
    Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_commutator a a

/-- Rotating the spins about `b` changes the tensor operator as rotating its vector does: since
`a + t (b × a)` is `a` rotated about the axis of `b` by the angle `t |b|` to first order (by the
angle `t` when `b` is a unit vector),
`S₁₂(a + t (b × a)) = S₁₂(a) - i t [S · b, S₁₂(a)] + t² S₁₂(b × a)`
identifies `-i [S · b, S₁₂(a)]` as the first-order change of `S₁₂` under that rotation of `a`. -/
theorem tensorForceOperatorAt_add_smul_cross (a b : Fin 3 → ℝ) (t : ℝ) :
    tensorForceOperatorAt (a + t • (b ⨯₃ a)) = tensorForceOperatorAt a -
      ((t : ℂ) * Complex.I) •
        ((tensor pauliSpinHalf pauliSpinHalf).Jalong b * tensorForceOperatorAt a -
          tensorForceOperatorAt a * (tensor pauliSpinHalf pauliSpinHalf).Jalong b) +
      ((t : ℂ) ^ 2) • tensorForceOperatorAt (b ⨯₃ a) := by
  have hd : (a + t • (b ⨯₃ a)) ⬝ᵥ (a + t • (b ⨯₃ a)) =
      a ⬝ᵥ a + t ^ 2 * ((b ⨯₃ a) ⬝ᵥ (b ⨯₃ a)) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_cross_self,
      smul_eq_mul]
    rw [dotProduct_comm (b ⨯₃ a) a, dot_cross_self]
    ring
  have hI : ((t : ℂ) * Complex.I) * (3 * Complex.I) = -(3 * t) := by
    linear_combination (3 * (t : ℂ)) * Complex.I_sq
  rw [Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_commutator, smul_smul, hI]
  simp only [tensorForceOperatorAt_def, hd, vectorMatrix_add, vectorMatrix_smul, map_add, map_smul,
    map_add_left, map_add_right, map_smul_left, map_smul_right, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow]
  module

/-- The tensor operator does not commute with the total spin: there are vectors `a` and `b` for
which `S · b` does not commute with `S₁₂(a)`. For instance the spin component along the third axis
does not commute with the tensor operator along the first axis. -/
theorem exists_not_commute_Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt :
    ∃ a b : Fin 3 → ℝ,
      ¬ Commute ((tensor pauliSpinHalf pauliSpinHalf).Jalong b) (tensorForceOperatorAt a) := by
  refine ⟨Pi.single 0 1, Pi.single 2 1, fun h ↦ ?_⟩
  have h' := Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt_commutator (Pi.single 0 1)
    (Pi.single 2 1)
  have hc : (Pi.single 2 1 : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [cross_apply]
  rw [h.eq, sub_self, hc] at h'
  -- Compare the entries `((1, 1), (0, 0))` of both sides in the product basis.
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have := congrFun (congrFun
    (congrArg (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)) h') (1, 1)) (0, 0)
  simp only [map_zero, map_smul, map_add, b, TensorProduct.toMatrix_map_toEuclideanLin,
    vectorMatrix_single] at this
  simp [pauliMatrix] at this

/-! ### The tensor operator on the orbital-spin space -/

/-- The bounded scalar action of `ℂ` on the operators on `ℂ² ⊗ ℂ²`, which instance synthesis does
not find through the normed space structure of `ℂ² ⊗ ℂ² →L[ℂ] ℂ² ⊗ ℂ²`; it is needed to
differentiate the operator-valued tensor operator field. -/
private local instance : IsBoundedSMul ℂ (ℂ² ⊗[ℂ] ℂ² →L[ℂ] ℂ² ⊗[ℂ] ℂ²) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := ℂ² ⊗[ℂ] ℂ² →L[ℂ] ℂ² ⊗[ℂ] ℂ²)

/-- The tensor operator `S₁₂(r̂)` on the orbital-spin space of two spin-`1/2` particles: it
multiplies a wave function `ψ : ℝ³ → ℂ² ⊗ ℂ²` of the relative position `r` by the tensor operator
`S₁₂(r / |r|)` at the direction of `r`. At the origin, where the direction is undefined, it
multiplies by `S₁₂(0) = 0`. -/
noncomputable def tensorForceOperator :
    Module.End ℂ (EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²) :=
  LinearMap.piMap fun x ↦ tensorForceOperatorAt (‖x‖⁻¹ • x).ofLp

/-- `(S₁₂ ψ)(r) = S₁₂(r / |r|) ψ(r)`. -/
@[simp]
theorem tensorForceOperator_apply (ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tensorForceOperator ψ x = tensorForceOperatorAt (‖x‖⁻¹ • x).ofLp (ψ x) :=
  (rfl)

/-- `(S₁₂ ψ)(r) = |r|⁻² S₁₂(r) ψ(r)`: the tensor operator at the direction of `r` is the
homogeneous quadratic tensor operator at `r` divided by `|r|²`. -/
theorem tensorForceOperator_apply_eq_inv_norm_sq_smul
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²) (x : EuclideanSpace ℝ (Fin 3)) :
    tensorForceOperator ψ x =
      (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) • tensorForceOperatorAt x.ofLp (ψ x) := by
  simp [inv_pow]

/-- The tensor operator `S₁₂(r)`, as a continuous linear operator on the spin space, depends
differentiably on `r`, being a quadratic polynomial in `r`. -/
theorem differentiable_toContinuousLinearMap_tensorForceOperatorAt :
    Differentiable ℝ fun y : EuclideanSpace ℝ (Fin 3) ↦
      LinearMap.toContinuousLinearMap (tensorForceOperatorAt y.ofLp) := by
  intro x
  simp only [tensorForceOperatorAt_eq_sum, map_sum, map_smul]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hc : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y.ofLp i * y.ofLp j -
      if i = j then y.ofLp ⬝ᵥ y.ofLp else 0) x := by
    split_ifs <;> simp only [dotProduct, Fin.sum_univ_three] <;> fun_prop
  exact (Complex.ofRealCLM.differentiableAt.comp x hc).smul_const
    (F := ℂ² ⊗[ℂ] ℂ² →L[ℂ] ℂ² ⊗[ℂ] ℂ²) _

/-- The wave function `r ↦ S₁₂(r) ψ(r)` is differentiable wherever `ψ` is, the tensor operator
`S₁₂(r)` being a quadratic polynomial in `r`. -/
theorem differentiableAt_tensorForceOperatorAt_apply
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ tensorForceOperatorAt y.ofLp (ψ y)) x :=
  (differentiable_toContinuousLinearMap_tensorForceOperatorAt x).clm_apply_restrictScalars hψ

/-- The tensor operator `S₁₂(r̂)` on the orbital-spin space keeps a wave function differentiable
away from the origin: if `ψ` is differentiable at `r ≠ 0`, so is `S₁₂ ψ`. -/
theorem differentiableAt_tensorForceOperator
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (tensorForceOperator ψ) x := by
  rw [funext (tensorForceOperator_apply_eq_inv_norm_sq_smul ψ)]
  exact (Complex.ofRealCLM.differentiableAt.comp x
      ((differentiableAt_id.norm_sq ℝ).inv (by simpa using hx))).smul
    (differentiableAt_tensorForceOperatorAt_apply hψ)

/-- The orbital angular momentum of the quadratic tensor operator field `r ↦ S₁₂(r)` is
`-[S · b, S₁₂(r)]`, its commutator `[S₁₂(r), S · b]` with the total spin:
`(L · b) S₁₂ (r) = S₁₂(r) (S · b) - (S · b) S₁₂(r)`. Rotating the
position changes `S₁₂(r)` as rotating the spins does
(`tensorForceOperatorAt_add_smul_cross`). -/
theorem orbitalAngularMomentumAlong_toContinuousLinearMap_tensorForceOperatorAt (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    orbitalAngularMomentumAlong b
        (fun y ↦ LinearMap.toContinuousLinearMap (tensorForceOperatorAt y.ofLp)) x =
      LinearMap.toContinuousLinearMap
        (tensorForceOperatorAt x.ofLp * (tensor pauliSpinHalf pauliSpinHalf).Jalong b -
          (tensor pauliSpinHalf pauliSpinHalf).Jalong b * tensorForceOperatorAt x.ofLp) := by
  set w := TauCeti.euclideanCrossProduct (WithLp.toLp 2 b) x
  set S := (tensor pauliSpinHalf pauliSpinHalf).Jalong b
  set T := tensorForceOperatorAt x.ofLp
  set K : Module.End ℂ (ℂ² ⊗[ℂ] ℂ²) ≃ₗ[ℂ] _ := LinearMap.toContinuousLinearMap
  -- Along the rotation orbit `x + t w`, `S₁₂(x + t w) = S₁₂(x) - i t [S · b, S₁₂(x)] + t² S₁₂(w)`.
  have hexp : (fun t : ℝ ↦ K (tensorForceOperatorAt (x + t • w).ofLp)) =
      fun t : ℝ ↦ K T - ((t : ℂ) * Complex.I) • K (S * T - T * S) +
        ((t : ℂ) ^ 2) • K (tensorForceOperatorAt (b ⨯₃ x.ofLp)) := by
    funext t
    simp [w, tensorForceOperatorAt_add_smul_cross, T, S]
  have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const Complex.I
  have hc2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).ofReal_comp
  have hd : HasDerivAt (fun t : ℝ ↦ K (tensorForceOperatorAt (x + t • w).ofLp))
      (-(Complex.I • K (S * T - T * S))) 0 := by
    rw [hexp]
    exact (((hasDerivAt_const (0 : ℝ) (K T)).sub (hc.smul_const (K (S * T - T * S)))).add
      (hc2.smul_const (K (tensorForceOperatorAt (b ⨯₃ x.ofLp))))).congr_deriv (by simp)
  rw [orbitalAngularMomentumAlong_eq_of_hasDerivAt b
    (differentiable_toContinuousLinearMap_tensorForceOperatorAt x) hd]
  ext v
  simp [smul_smul]

/-- The quadratic tensor operator `r ↦ S₁₂(r) = |r|² S₁₂(r̂)` commutes with the total angular
momentum `J = L + S` of the two particles: `J · b (S₁₂ ψ) = S₁₂ (J · b ψ)` at every point at which
the wave function `ψ` is differentiable. -/
theorem totalAngularMomentumAlong_tensorForceOperatorAt_apply (b : Fin 3 → ℝ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : DifferentiableAt ℝ ψ x) :
    totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf)
        (fun y ↦ tensorForceOperatorAt y.ofLp (ψ y)) x =
      tensorForceOperatorAt x.ofLp
        (totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf) ψ x) := by
  have h := totalAngularMomentumAlong_clm_apply_of_orbitalAngularMomentumAlong_eq b
    (tensor pauliSpinHalf pauliSpinHalf)
    (differentiable_toContinuousLinearMap_tensorForceOperatorAt x) hψ fun v ↦ by
      simp [orbitalAngularMomentumAlong_toContinuousLinearMap_tensorForceOperatorAt]
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  exact h

/-- The tensor operator `S₁₂(r̂)` on the orbital-spin space commutes with the total angular
momentum `J = L + S` of the two particles: `J · b (S₁₂ ψ) = S₁₂ (J · b ψ)` at every point `r ≠ 0`
at which the wave function `ψ` is differentiable. There `S₁₂ ψ` is differentiable as well
(`differentiableAt_tensorForceOperator`), so both sides are genuine derivatives. -/
theorem totalAngularMomentumAlong_tensorForceOperator (b : Fin 3 → ℝ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) :
    totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf) (tensorForceOperator ψ) x =
      tensorForceOperator
        (totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf) ψ) x := by
  rw [funext (tensorForceOperator_apply_eq_inv_norm_sq_smul ψ),
    totalAngularMomentumAlong_smul_comp_norm (f := fun s ↦ (((s ^ 2)⁻¹ : ℝ) : ℂ)) b _
      (Complex.ofRealCLM.differentiableAt.comp x
        ((differentiableAt_id.norm_sq ℝ).inv (by simpa using hx)))
      (differentiableAt_tensorForceOperatorAt_apply hψ),
    totalAngularMomentumAlong_tensorForceOperatorAt_apply b hψ,
    tensorForceOperator_apply_eq_inv_norm_sq_smul]

/-- The tensor operator `S₁₂(r̂)` does not commute with the orbital angular momentum: there are
a vector `b` and a smooth compactly supported wave function `ψ` vanishing near the origin, with
`S₁₂ ψ` differentiable everywhere, such that `L · b (S₁₂ ψ) ≠ S₁₂ (L · b ψ)`. Both orders are thus
compared on wave functions at which every derivative involved exists. Since `S₁₂` commutes with
`J · b = L · b + S · b` (`totalAngularMomentumAlong_tensorForceOperator`), it then does not commute
with the spin part `S · b` either. -/
theorem exists_orbitalAngularMomentumAlong_tensorForceOperator_ne :
    ∃ (b : Fin 3 → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ² ⊗[ℂ] ℂ²), ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧ Differentiable ℝ (tensorForceOperator ψ) ∧
      orbitalAngularMomentumAlong b (tensorForceOperator ψ) ≠
        tensorForceOperator (orbitalAngularMomentumAlong b ψ) := by
  obtain ⟨a, b, hab⟩ := exists_not_commute_Jalong_tensor_pauliSpinHalf_tensorForceOperatorAt
  set S := (tensor pauliSpinHalf pauliSpinHalf).Jalong b
  have ha : a ≠ 0 := by
    rintro rfl
    exact hab (by simp [Commute, SemiconjBy])
  set x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 a
  have hx : x ≠ 0 := fun h ↦ ha (by simpa [x] using congrArg WithLp.ofLp h)
  obtain ⟨v, hv⟩ : ∃ v, S (tensorForceOperatorAt a v) ≠ tensorForceOperatorAt a (S v) := by
    by_contra! h
    exact hab (LinearMap.ext fun v ↦ by simpa using h v)
  -- The witness is `v` times a bump `φ` equal to `1` near `x` and vanishing near the origin.
  obtain ⟨φ, hφ, -, hφ1, hφc, hφ0⟩ :=
    (isCompact_singleton (x := x)).exists_contDiff_cutoff_eventuallyEq_one isOpen_compl_singleton
      (Set.singleton_subset_iff.2 hx)
  replace hφ1 : φ =ᶠ[nhds x] 1 := hφ1 x rfl
  set g : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ (φ y : ℂ)
  have hψ : (fun y ↦ g y • v) =ᶠ[nhds x] fun _ ↦ v := hφ1.mono fun y hy ↦ by simp [g, hy]
  have hsmooth : ContDiff ℝ ∞ fun y ↦ g y • v :=
    (Complex.ofRealCLM.contDiff.comp hφ).smul contDiff_const
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport fun y ↦ g y • v :=
    fun h0 ↦ hφ0 (tsupport_comp_subset Complex.ofReal_zero φ (tsupport_smul_subset_left _ _ h0)) rfl
  refine ⟨b, fun y ↦ g y • v, hsmooth, (hφc.comp_left Complex.ofReal_zero).smul_right, h0,
    fun y ↦ ?_, fun h ↦ hv ?_⟩
  · -- Away from the origin `S₁₂` keeps `ψ` differentiable; near the origin `S₁₂ ψ` vanishes.
    rcases eq_or_ne y 0 with rfl | hy
    · refine (differentiableAt_const 0).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with z hz
      simp [hz]
    · exact differentiableAt_tensorForceOperator hy (hsmooth.differentiable (by simp) y)
  -- Near `x` the wave function is the constant `v`, so `L · b ψ` vanishes at `x`, and
  -- `L · b (S₁₂ ψ)` at `x` is that of `S₁₂` applied to the constant.
  have hL : orbitalAngularMomentumAlong b (tensorForceOperator fun _ ↦ v) x = 0 := by
    have hT : tensorForceOperator (fun y ↦ g y • v) =ᶠ[nhds x] tensorForceOperator fun _ ↦ v :=
      hψ.mono fun y hy ↦ by simp only [tensorForceOperator_apply, hy]
    rw [← orbitalAngularMomentumAlong_eq_of_eventuallyEq b hT, congrFun h x,
      tensorForceOperator_apply, orbitalAngularMomentumAlong_eq_of_eventuallyEq b hψ,
      orbitalAngularMomentumAlong_const, Pi.zero_apply, map_zero]
  -- `J · b` commutes with `S₁₂` on the constant `v` at `x`, and its orbital part `hL` vanishes
  -- there, so the spin part `S · b` commutes with `S₁₂(x̂) = |x|⁻² S₁₂(a)` on `v`: dividing out
  -- `|x|⁻² ≠ 0` contradicts `hv`.
  have hJ := totalAngularMomentumAlong_tensorForceOperator b hx
    (differentiableAt_const (c := v))
  rw [totalAngularMomentumAlong_def, hL] at hJ
  simp only [orbitalAngularMomentumAlong_const, tensorForceOperator_apply_eq_inv_norm_sq_smul,
    totalAngularMomentumAlong_def, Pi.zero_apply, zero_add, map_smul, x] at hJ
  exact smul_right_injective _ (by simpa using ha) hJ

/-! ### The orbital character and the angular averages -/

section AngularAverage

open MeasureTheory Metric Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The spin vector `S₁₂(r) χ` depends continuously on `r`. -/
theorem continuous_tensorForceOperatorAt_apply (χ : ℂ² ⊗[ℂ] ℂ²) :
    Continuous fun y : ℝ³ ↦ tensorForceOperatorAt y.ofLp χ := by
  simpa using differentiable_toContinuousLinearMap_tensorForceOperatorAt.continuous.clm_apply
    (continuous_const (y := χ))

/-- **The orbital character of the tensor operator.** Every matrix element `⟪χ', S₁₂(r) χ⟫` of
the quadratic tensor operator `S₁₂(r) = |r|² S₁₂(r̂)` is a harmonic homogeneous polynomial of
degree two in the relative position `r`. On the unit sphere the matrix elements of `S₁₂(r̂)` are
therefore spherical harmonics of degree two: multiplying a wave function of orbital angular
momentum zero by `S₁₂(r̂)` produces one of orbital angular momentum two. -/
theorem exists_mem_harmonicSubmodule_eval_eq_inner_tensorForceOperatorAt_apply
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) :
    ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ 2, ∀ a : Fin 3 → ℝ,
      MvPolynomial.eval (fun i ↦ (a i : ℂ)) p = inner ℂ χ' (tensorForceOperatorAt a χ) := by
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3, inner ℂ χ' (map (toEuclideanLin (pauliMatrix (Sum.inr i)))
      (toEuclideanLin (pauliMatrix (Sum.inr j))) χ) •
    (Fintype.card (Fin 3) • (MvPolynomial.X i * MvPolynomial.X j) -
      (if i = j then MvPolynomial.normSq (Fin 3) ℂ else 0)),
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (MvPolynomial.card_nsmul_X_mul_X_sub_ite_normSq_mem_harmonicSubmodule i j), fun a ↦ ?_⟩
  have h := MvPolynomial.eval_ringHom_card_nsmul_X_mul_X_sub_ite_normSq Complex.ofRealHom a
  simp only [Complex.ofRealHom_eq_coe, Fintype.card_fin, Nat.cast_ofNat] at h
  simp only [map_sum, MvPolynomial.smul_eval, Fintype.card_fin, h, tensorForceOperatorAt_eq_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable (μ : Measure ℝ³) [μ.IsAddHaarMeasure]

/-- **The angular average of the tensor operator vanishes**: `∫_{S²} S₁₂(n) χ dσ(n) = 0`, since
each coefficient `3 nᵢ nⱼ - δᵢⱼ` of `S₁₂(n)` is a spherical harmonic of degree two. Here `σ` is
the sphere measure `μ.toSphere` of an additive Haar measure `μ` on `ℝ³`. -/
theorem integral_toSphere_tensorForceOperatorAt_apply_eq_zero (χ : ℂ² ⊗[ℂ] ℂ²) :
    ∫ x : sphere (0 : ℝ³) 1,
      tensorForceOperatorAt (x : ℝ³).ofLp χ ∂μ.toSphere = 0 := by
  -- The coefficient of `σᵢ ⊗ σⱼ` is a harmonic homogeneous quadratic, which integrates to zero.
  have hc (i j : Fin 3) (x : sphere (0 : ℝ³) 1) :
      (3 * (x : ℝ³) i * (x : ℝ³) j - if i = j then (x : ℝ³).ofLp ⬝ᵥ (x : ℝ³).ofLp else 0) =
        MvPolynomial.sphereEval (Fintype.card (Fin 3) • (MvPolynomial.X i * MvPolynomial.X j) -
          if i = j then MvPolynomial.normSq (Fin 3) ℝ else 0) x := by
    rw [MvPolynomial.sphereEval_card_nsmul_X_mul_X_sub_ite_normSq_apply, Fintype.card_fin,
      Nat.cast_ofNat]
  simp only [tensorForceOperatorAt_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply, hc]
  refine (integral_finsetSum _ fun i _ ↦ ?_).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
  · exact integrable_finsetSum _ fun j _ ↦
      ((MvPolynomial.sphereEval _).integrable _).ofReal.smul_const _
  refine (integral_finsetSum _ fun j _ ↦ ?_).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
  · exact ((MvPolynomial.sphereEval _).integrable _).ofReal.smul_const _
  rw [integral_smul_const, integral_complex_ofReal,
    MvPolynomial.integral_sphereEval_eq_zero_of_mem_harmonicSubmodule μ
      (MvPolynomial.card_nsmul_X_mul_X_sub_ite_normSq_mem_harmonicSubmodule i j) two_ne_zero,
    Complex.ofReal_zero, zero_smul]

/-- The angular average of every matrix element of the tensor operator vanishes:
`∫_{S²} ⟪χ', S₁₂(n) χ⟫ dσ(n) = 0`. -/
theorem integral_toSphere_inner_tensorForceOperatorAt_apply_eq_zero (χ' χ : ℂ² ⊗[ℂ] ℂ²) :
    ∫ x : sphere (0 : ℝ³) 1,
      inner ℂ χ' (tensorForceOperatorAt (x : ℝ³).ofLp χ) ∂μ.toSphere = 0 := by
  rw [integral_inner ((continuous_tensorForceOperatorAt_apply χ).comp'
      continuous_subtypeVal).integrable_of_compactSpace,
    integral_toSphere_tensorForceOperatorAt_apply_eq_zero, inner_zero_right]

/-- The angular average of `⟪S₁₂(n) χ', S₁₂(n) χ⟫` for `χ` in the spin triplet:
`∫_{S²} ⟪S₁₂(n) χ', S₁₂(n) χ⟫ dσ(n) = 8 |S²| ⟪χ', χ⟫`, where `|S²|` is the total mass of the sphere
measure. So `n ↦ S₁₂(n) χ / √8` has the angular norm of the constant `χ`. -/
theorem integral_toSphere_inner_tensorForceOperatorAt_apply_tensorForceOperatorAt_apply
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ∫ x : sphere (0 : ℝ³) 1,
      inner ℂ (tensorForceOperatorAt (x : ℝ³).ofLp χ')
        (tensorForceOperatorAt (x : ℝ³).ofLp χ) ∂μ.toSphere =
      8 * μ.toSphere.real univ * inner ℂ χ' χ := by
  have h (x : sphere (0 : ℝ³) 1) :
      inner ℂ (tensorForceOperatorAt (x : ℝ³).ofLp χ')
        (tensorForceOperatorAt (x : ℝ³).ofLp χ) =
      8 * inner ℂ χ' χ - 2 * inner ℂ χ' (tensorForceOperatorAt (x : ℝ³).ofLp χ) := by
    rw [(LinearMap.isSymmetric_iff_isSelfAdjoint _).2 (isSelfAdjoint_tensorForceOperatorAt _),
      tensorForceOperatorAt_tensorForceOperatorAt_apply_of_norm_eq_one (by simp) hχ,
      inner_sub_right, inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²),
      inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²)]
  simp_rw [h]
  rw [integral_sub (integrable_const _), integral_const_mul, integral_const_mul,
    integral_toSphere_inner_tensorForceOperatorAt_apply_eq_zero, integral_const]
  · simp only [Complex.real_smul, mul_zero, sub_zero]
    ring
  · exact ((((continuous_tensorForceOperatorAt_apply χ).comp'
      continuous_subtypeVal).integrable_of_compactSpace).const_inner χ').const_mul 2

end AngularAverage

end EpsilonEridani.QuantumMechanics.SpinHalf
