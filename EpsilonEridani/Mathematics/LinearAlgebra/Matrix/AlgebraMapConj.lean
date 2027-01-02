/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import EpsilonEridani.Mathematics.Data.Matrix.Mul
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Data.Matrix.Mul

/-!
# Matrix conjugation through an algebra map

Invertible matrices over a commutative base semiring `R` act by conjugation on matrices
over an `R`-algebra `A` via Mathlib's `MulSemiringAction.toAlgAut`. Taking `A` to be a
noncommutative operator algebra models classical (c-number) gauge rotations of operator-valued
colour matrices. The trace and transpose laws give gauge invariance for both orientations of
the colour trace, using Tau Ceti's `Matrix.GeneralLinearGroup.inverseTranspose` for the
transposed orientation.
-/

public section

namespace EpsilonEridani

open Matrix

variable {ι R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

/-- Invertible base matrices act by conjugation through algebra automorphisms. -/
def conjAlgAutOfAlgebraMap (R : Type*) [CommSemiring R] [Algebra R A] :
    (Matrix ι ι R)ˣ →* (Matrix ι ι A ≃ₐ[R] Matrix ι ι A) :=
  ((MulSemiringAction.toAlgAut (ConjAct (Matrix ι ι A)ˣ) R (Matrix ι ι A)).comp
    ConjAct.toConjAct.toMonoidHom).comp (Units.map (algebraMap R A).mapMatrix.toMonoidHom)

/-- The action multiplies by the embedded unit on the left and its inverse on the right. -/
theorem conjAlgAutOfAlgebraMap_apply (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    conjAlgAutOfAlgebraMap R U X =
      (U : Matrix ι ι R).map (algebraMap R A) * X *
        (↑U⁻¹ : Matrix ι ι R).map (algebraMap R A) := by
  simp only [conjAlgAutOfAlgebraMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct, Units.coe_map, Units.coe_map_inv, RingHom.coe_toMonoidHom,
    RingHom.mapMatrix_apply]

/-- Conjugation transports a matrix of scalar multiples by acting on its scalar matrix. -/
@[simp]
theorem conjAlgAutOfAlgebraMap_map_smul (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι R) (a : A) :
    conjAlgAutOfAlgebraMap R U (X.map (· • a)) =
      (conjAlgAutOfAlgebraMap R U X).map (· • a) := by
  have h : (algebraMap R A : R → A) = (· • (1 : A)) :=
    funext (Algebra.algebraMap_eq_smul_one (R := R) (A := A))
  simp only [conjAlgAutOfAlgebraMap_apply, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id,
    h, Matrix.map_smul_mul_map_smul, one_mul, mul_one]

-- Reduce the trace before simp distributes the automorphism over a matrix product.
/-- Conjugation by an invertible base matrix preserves trace. -/
@[simp↓]
theorem trace_conjAlgAutOfAlgebraMap (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    (conjAlgAutOfAlgebraMap R U X).trace = X.trace := by
  rw [conjAlgAutOfAlgebraMap_apply, mul_assoc, trace_map_algebraMap_mul_comm, mul_assoc,
    Matrix.map_mul_map_eq_one (↑U⁻¹ : Matrix ι ι R) (algebraMap R A) U.inv_mul, mul_one]

/-- Transposing the conjugated matrix transports the action to the inverse transpose. -/
@[simp]
theorem transpose_conjAlgAutOfAlgebraMap (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    (conjAlgAutOfAlgebraMap R U X)ᵀ =
      conjAlgAutOfAlgebraMap R (GeneralLinearGroup.inverseTranspose U) Xᵀ := by
  rw [conjAlgAutOfAlgebraMap_apply, conjAlgAutOfAlgebraMap_apply,
    transpose_mul_map_algebraMap, transpose_map_algebraMap_mul,
    GeneralLinearGroup.coe_inverseTranspose, GeneralLinearGroup.coe_inv_inverseTranspose,
    mul_assoc]

end EpsilonEridani
