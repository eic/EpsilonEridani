/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.End.DiagonalActionExtensions
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# The derivation of a graded algebra given by the degree

Let `A` be an `R`-algebra graded by `𝒜 : ι → Submodule R A`, and `w : ι →+ R` an additive map. Since
degrees add under multiplication, the linear map that multiplies an element of degree `i` by `w i`,
Tau Ceti's `DirectSum.IsInternal.diagonalAlgHom`, satisfies the Leibniz rule. For a grading by `ℕ`
and `w` the cast `ℕ → R` it is the Euler operator. Mathlib's `Derivation` is restricted to
commutative algebras, so the derivation is given in two forms: as a Tau Ceti `BimoduleDerivation`
for an arbitrary algebra, and as a `Derivation` for a commutative one.

This is the analogue for associative algebras of Mathlib's `LieDerivation.ofGrading`. The
construction and the proof of the Leibniz rule follow Tau Ceti's `AddMonoidAlgebra.weightDerivation`
(`TauCeti.Algebra.MonoidAlgebra.WeightDerivation`), generalised from monoid algebras to graded
algebras.

## Main definitions

* `TauCeti.BimoduleDerivation.ofGrading`: the derivation of a graded algebra acting on `𝒜 i` as
  multiplication by `w i`.
* `Derivation.ofGrading`: the same map as a `Derivation` of a graded commutative algebra.
-/

public section

open DirectSum

namespace TauCeti.BimoduleDerivation

variable {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [DecidableEq ι]
  [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (w : ι →+ R)

/-- The derivation of a graded algebra that multiplies the elements of degree `i` by `w i`, for an
additive map `w` from the degrees to the scalars. -/
noncomputable def ofGrading : BimoduleDerivation R A A where
  toLinearMap := (Decomposition.isInternal 𝒜).diagonalAlgHom w
  map_one_eq_zero' := by
    simp [IsInternal.diagonalAlgHom_apply_of_mem _ w (SetLike.GradedOne.one_mem (A := 𝒜))]
  leibniz' a b := by
    induction a using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
    | homogeneous a =>
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add b b' hb hb' =>
        simp only [mul_add, map_add, hb, hb', MulOpposite.op_add, add_smul, smul_add]; abel
      | homogeneous b =>
        simp [IsInternal.diagonalAlgHom_apply_of_mem _ w
          (SetLike.GradedMul.mul_mem a.property b.property), add_smul, add_comm]

/-- The linear map underlying `ofGrading 𝒜 w` is the diagonal endomorphism with weights `w`. -/
theorem toLinearMap_ofGrading :
    (ofGrading 𝒜 w).toLinearMap = (Decomposition.isInternal 𝒜).diagonalAlgHom w :=
  (rfl)

/-- The derivation `ofGrading 𝒜 w` is the diagonal endomorphism with weights `w`. -/
theorem ofGrading_apply (a : A) :
    ofGrading 𝒜 w a = (Decomposition.isInternal 𝒜).diagonalAlgHom w a :=
  (rfl)

variable {𝒜} in
/-- On an element of degree `i`, the derivation `ofGrading 𝒜 w` is multiplication by `w i`. -/
theorem ofGrading_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) : ofGrading 𝒜 w a = w i • a :=
  IsInternal.diagonalAlgHom_apply_of_mem _ w ha

/-- Subtype-coercion form of `ofGrading_of_mem`. -/
@[simp]
theorem ofGrading_coe {i : ι} (a : 𝒜 i) : ofGrading 𝒜 w (a : A) = w i • (a : A) :=
  ofGrading_of_mem w a.property

/-- The derivation `ofGrading 𝒜 w` multiplies the component of degree `i` by `w i`. -/
@[simp]
theorem decompose_ofGrading (a : A) (i : ι) :
    decompose 𝒜 (ofGrading 𝒜 w a) i = w i • decompose 𝒜 a i := by
  rw [ofGrading_apply, IsInternal.decompose_diagonalAlgHom]

end TauCeti.BimoduleDerivation

namespace Derivation

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [DecidableEq ι]
  [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (w : ι →+ R)

/-- The derivation of a graded commutative algebra that multiplies the elements of degree `i` by
`w i`, for an additive map `w` from the degrees to the scalars. -/
noncomputable def ofGrading : Derivation R A A where
  toLinearMap := (Decomposition.isInternal 𝒜).diagonalAlgHom w
  map_one_eq_zero' := (TauCeti.BimoduleDerivation.ofGrading 𝒜 w).map_one_eq_zero
  leibniz' a b :=
    ((TauCeti.BimoduleDerivation.ofGrading 𝒜 w).leibniz a b).trans (by
      simp [TauCeti.BimoduleDerivation.ofGrading_apply, mul_comm b])

/-- The linear map underlying `ofGrading 𝒜 w` is the diagonal endomorphism with weights `w`. -/
theorem toLinearMap_ofGrading :
    (ofGrading 𝒜 w).toLinearMap = (Decomposition.isInternal 𝒜).diagonalAlgHom w :=
  (rfl)

/-- The derivation `ofGrading 𝒜 w` is the diagonal endomorphism with weights `w`. -/
theorem ofGrading_apply (a : A) :
    ofGrading 𝒜 w a = (Decomposition.isInternal 𝒜).diagonalAlgHom w a :=
  (rfl)

variable {𝒜} in
/-- On an element of degree `i`, the derivation `ofGrading 𝒜 w` is multiplication by `w i`. -/
theorem ofGrading_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) : ofGrading 𝒜 w a = w i • a :=
  IsInternal.diagonalAlgHom_apply_of_mem _ w ha

/-- Subtype-coercion form of `ofGrading_of_mem`. -/
@[simp]
theorem ofGrading_coe {i : ι} (a : 𝒜 i) : ofGrading 𝒜 w (a : A) = w i • (a : A) :=
  ofGrading_of_mem w a.property

/-- The derivation `ofGrading 𝒜 w` multiplies the component of degree `i` by `w i`. -/
@[simp]
theorem decompose_ofGrading (a : A) (i : ι) :
    decompose 𝒜 (ofGrading 𝒜 w a) i = w i • decompose 𝒜 a i := by
  rw [ofGrading_apply, IsInternal.decompose_diagonalAlgHom]

end Derivation
