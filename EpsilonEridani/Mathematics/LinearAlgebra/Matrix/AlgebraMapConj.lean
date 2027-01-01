/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Data.Matrix.Mul

/-!
# Matrix conjugation through an algebra map

Matrices over a commutative base semiring act by conjugation on matrices over an algebra
via Mathlib's `MulSemiringAction.toAlgAut`. Entrywise centrality gives trace invariance and
intertwines transpose with conjugation by the inverse transpose of the acting matrix,
using Tau Ceti's `Matrix.GeneralLinearGroup.inverseTranspose`.
-/

public section

namespace Matrix

variable {ι κ η R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Transpose reverses a product whose left factor comes from the base semiring. -/
theorem transpose_map_algebraMap_mul [Fintype κ] (U : Matrix ι κ R)
    (X : Matrix κ η A) :
    (U.map (algebraMap R A) * X)ᵀ = Xᵀ * Uᵀ.map (algebraMap R A) := by
  ext i j
  simp only [transpose_apply, Matrix.mul_apply, Matrix.map_apply, Algebra.commutes]

/-- Transpose reverses a product whose right factor comes from the base semiring. -/
theorem transpose_mul_map_algebraMap [Fintype κ] (U : Matrix κ η R)
    (X : Matrix ι κ A) :
    (X * U.map (algebraMap R A))ᵀ = Uᵀ.map (algebraMap R A) * Xᵀ := by
  have h := congrArg Matrix.transpose (transpose_map_algebraMap_mul Uᵀ Xᵀ)
  simpa only [transpose_transpose, ← Matrix.transpose_map] using h.symm

/-- A factor coming from the base semiring commutes with the other factor under the trace. -/
theorem trace_map_algebraMap_mul [Fintype ι] [Fintype κ] (U : Matrix ι κ R)
    (X : Matrix κ ι A) :
    (U.map (algebraMap R A) * X).trace = (X * U.map (algebraMap R A)).trace := by
  rw [← trace_transpose (U.map (algebraMap R A) * X), transpose_map_algebraMap_mul,
    Matrix.transpose_map, trace_transpose_mul]

end Matrix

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
      U.val.map (algebraMap R A) * X * U.inv.map (algebraMap R A) := by
  change ConjAct.toConjAct (Units.map (algebraMap R A).mapMatrix.toMonoidHom U) • X = _
  simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.inv_eq_val_inv,
    Units.coe_map, Units.coe_map_inv, RingHom.coe_toMonoidHom, RingHom.mapMatrix_apply]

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
  rw [conjAlgAutOfAlgebraMap_apply, mul_assoc, trace_map_algebraMap_mul, mul_assoc,
    Matrix.map_mul_map_eq_one U.inv (algebraMap R A) U.inv_val, mul_one]

/-- Transposing the conjugated matrix transports the action to the inverse transpose. -/
@[simp]
theorem transpose_conjAlgAutOfAlgebraMap (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    (conjAlgAutOfAlgebraMap R U X)ᵀ =
      conjAlgAutOfAlgebraMap R (GeneralLinearGroup.inverseTranspose U) Xᵀ := by
  have hVal : (GeneralLinearGroup.inverseTranspose U).val = U.invᵀ := by
    rw [Units.inv_eq_val_inv, GeneralLinearGroup.coe_inverseTranspose]
  have hInv : (GeneralLinearGroup.inverseTranspose U).inv = U.valᵀ := by
    rw [Units.inv_eq_val_inv, GeneralLinearGroup.coe_inv_inverseTranspose]
  rw [conjAlgAutOfAlgebraMap_apply, conjAlgAutOfAlgebraMap_apply,
    transpose_mul_map_algebraMap, transpose_map_algebraMap_mul, hVal, hInv, mul_assoc]

end EpsilonEridani
