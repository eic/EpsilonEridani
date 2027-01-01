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
import TauCeti.Algebra.DirectSum.HomogeneousExtend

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
    -- Both sides are bilinear in `a` and `b`, so they may be taken homogeneous.
    have h := decompose_lhom_ext₂ 𝒜 𝒜
      (f := (LinearMap.mul R A).compr₂ ((Decomposition.isInternal 𝒜).diagonalAlgHom w))
      (g := (LinearMap.mul R A).compl₁₂ .id ((Decomposition.isInternal 𝒜).diagonalAlgHom w) +
        (LinearMap.mul R A).compl₁₂ ((Decomposition.isInternal 𝒜).diagonalAlgHom w) .id)
      fun i j a ha b hb => by
        simp [IsInternal.diagonalAlgHom_apply_of_mem _ w ha,
          IsInternal.diagonalAlgHom_apply_of_mem _ w hb,
          IsInternal.diagonalAlgHom_apply_of_mem _ w (SetLike.GradedMul.mul_mem ha hb), add_smul,
          add_comm]
    simpa using congr($h a b)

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
theorem ofGrading_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) : ofGrading 𝒜 w a = w i • a := by
  rw [ofGrading_apply, IsInternal.diagonalAlgHom_apply_of_mem _ w ha]

/-- Subtype-coercion form of `ofGrading_of_mem`. -/
@[simp]
theorem ofGrading_coe {i : ι} (a : 𝒜 i) : ofGrading 𝒜 w (a : A) = w i • (a : A) :=
  ofGrading_of_mem w a.property

/-- The derivation `ofGrading 𝒜 w` multiplies the component of degree `i` by `w i`. -/
@[simp]
theorem decompose_ofGrading (a : A) (i : ι) :
    decompose 𝒜 (ofGrading 𝒜 w a) i = w i • decompose 𝒜 a i := by
  rw [ofGrading_apply, IsInternal.decompose_diagonalAlgHom]

/-- The linear map underlying the derivation with weight `0` is `0`. -/
@[simp]
theorem toLinearMap_ofGrading_zero : (ofGrading 𝒜 (0 : ι →+ R)).toLinearMap = 0 := by
  have h : ⇑(0 : ι →+ R) = 0 := funext AddMonoidHom.zero_apply
  rw [toLinearMap_ofGrading, h, map_zero]

/-- The linear map underlying `ofGrading 𝒜 w` is additive in the weight `w`. -/
@[simp]
theorem toLinearMap_ofGrading_add (w w' : ι →+ R) :
    (ofGrading 𝒜 (w + w')).toLinearMap =
      (ofGrading 𝒜 w).toLinearMap + (ofGrading 𝒜 w').toLinearMap := by
  have h : ⇑(w + w') = ⇑w + ⇑w' := funext (AddMonoidHom.add_apply w w')
  simp only [toLinearMap_ofGrading, h, map_add]

/-- The linear map underlying `ofGrading 𝒜 w` is homogeneous in the weight `w`. -/
@[simp]
theorem toLinearMap_ofGrading_smul (r : R) (w : ι →+ R) :
    (ofGrading 𝒜 (r • w)).toLinearMap = r • (ofGrading 𝒜 w).toLinearMap := by
  simp only [toLinearMap_ofGrading, AddMonoidHom.coe_smul, _root_.map_smul]

end TauCeti.BimoduleDerivation

namespace Derivation

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [DecidableEq ι]
  [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (w : ι →+ R)

/-- The derivation of a graded commutative algebra that multiplies the elements of degree `i` by
`w i`, for an additive map `w` from the degrees to the scalars. -/
noncomputable def ofGrading : Derivation R A A where
  toLinearMap := (Decomposition.isInternal 𝒜).diagonalAlgHom w
  map_one_eq_zero' := by
    rw [← TauCeti.BimoduleDerivation.ofGrading_apply, TauCeti.BimoduleDerivation.map_one_eq_zero]
  leibniz' a b := by
    rw [← TauCeti.BimoduleDerivation.ofGrading_apply, TauCeti.BimoduleDerivation.leibniz]
    simp [TauCeti.BimoduleDerivation.ofGrading_apply, mul_comm b]

/-- The linear map underlying `ofGrading 𝒜 w` is the diagonal endomorphism with weights `w`. -/
theorem toLinearMap_ofGrading :
    (ofGrading 𝒜 w).toLinearMap = (Decomposition.isInternal 𝒜).diagonalAlgHom w :=
  (rfl)

/-- On a graded commutative algebra, `Derivation.ofGrading` and
`TauCeti.BimoduleDerivation.ofGrading` have the same underlying linear map. -/
theorem toLinearMap_ofGrading_eq_bimoduleDerivation :
    (ofGrading 𝒜 w).toLinearMap = (TauCeti.BimoduleDerivation.ofGrading 𝒜 w).toLinearMap := by
  rw [toLinearMap_ofGrading, TauCeti.BimoduleDerivation.toLinearMap_ofGrading]

/-- The derivation `ofGrading 𝒜 w` is the diagonal endomorphism with weights `w`. -/
theorem ofGrading_apply (a : A) :
    ofGrading 𝒜 w a = (Decomposition.isInternal 𝒜).diagonalAlgHom w a :=
  (rfl)

variable {𝒜} in
/-- On an element of degree `i`, the derivation `ofGrading 𝒜 w` is multiplication by `w i`. -/
theorem ofGrading_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) : ofGrading 𝒜 w a = w i • a := by
  rw [ofGrading_apply, IsInternal.diagonalAlgHom_apply_of_mem _ w ha]

/-- Subtype-coercion form of `ofGrading_of_mem`. -/
@[simp]
theorem ofGrading_coe {i : ι} (a : 𝒜 i) : ofGrading 𝒜 w (a : A) = w i • (a : A) :=
  ofGrading_of_mem w a.property

/-- The derivation `ofGrading 𝒜 w` multiplies the component of degree `i` by `w i`. -/
@[simp]
theorem decompose_ofGrading (a : A) (i : ι) :
    decompose 𝒜 (ofGrading 𝒜 w a) i = w i • decompose 𝒜 a i := by
  rw [ofGrading_apply, IsInternal.decompose_diagonalAlgHom]

/-- The derivation with weight `0` is `0`. -/
@[simp]
theorem ofGrading_zero : ofGrading 𝒜 (0 : ι →+ R) = 0 := by
  ext a
  rw [← coeFn_coe, toLinearMap_ofGrading_eq_bimoduleDerivation,
    TauCeti.BimoduleDerivation.toLinearMap_ofGrading_zero]
  simp

/-- The derivation `ofGrading 𝒜 w` is additive in the weight `w`. -/
@[simp]
theorem ofGrading_add (w w' : ι →+ R) :
    ofGrading 𝒜 (w + w') = ofGrading 𝒜 w + ofGrading 𝒜 w' := by
  ext a
  rw [← coeFn_coe, toLinearMap_ofGrading_eq_bimoduleDerivation,
    TauCeti.BimoduleDerivation.toLinearMap_ofGrading_add]
  simp [← toLinearMap_ofGrading_eq_bimoduleDerivation]

/-- The derivation `ofGrading 𝒜 w` is homogeneous in the weight `w`. -/
@[simp]
theorem ofGrading_smul (r : R) (w : ι →+ R) : ofGrading 𝒜 (r • w) = r • ofGrading 𝒜 w := by
  ext a
  rw [← coeFn_coe, toLinearMap_ofGrading_eq_bimoduleDerivation,
    TauCeti.BimoduleDerivation.toLinearMap_ofGrading_smul]
  simp [← toLinearMap_ofGrading_eq_bimoduleDerivation]

end Derivation
