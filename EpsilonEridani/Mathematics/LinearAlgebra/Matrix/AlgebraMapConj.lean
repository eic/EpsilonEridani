/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Algebra.Unipotent

/-!
# Matrix conjugation through an algebra map

Matrices over a commutative base semiring act by conjugation on matrices over an algebra
via Tau Ceti's `Units.conjLinear`. Entrywise centrality gives trace invariance and
intertwines transpose with conjugation by the inverse transpose of the acting matrix.
-/

public section

namespace EpsilonEridani

open Matrix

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

variable [Fintype ι] [DecidableEq ι]

/-- The linear conjugation action of invertible base matrices on matrices over the algebra. -/
def conjLinearOfAlgebraMap (R : Type*) [CommSemiring R] [Algebra R A] :
    (Matrix ι ι R)ˣ →* Module.End R (Matrix ι ι A) :=
  (Units.conjLinear R).comp (Units.map (algebraMap R A).mapMatrix.toMonoidHom)

/-- The action multiplies by the embedded unit on the left and its inverse on the right. -/
theorem conjLinearOfAlgebraMap_apply (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    conjLinearOfAlgebraMap R U X =
      U.val.map (algebraMap R A) * X * U.inv.map (algebraMap R A) := by
  simp only [conjLinearOfAlgebraMap, MonoidHom.comp_apply, Units.conjLinear_apply,
    Units.inv_eq_val_inv, Units.coe_map, Units.coe_map_inv, RingHom.coe_toMonoidHom,
    RingHom.mapMatrix_apply]

/-- Conjugation by an invertible base matrix fixes the identity matrix. -/
@[simp]
theorem conjLinearOfAlgebraMap_one (U : (Matrix ι ι R)ˣ) :
    conjLinearOfAlgebraMap R U (1 : Matrix ι ι A) = 1 := by
  rw [conjLinearOfAlgebraMap_apply, mul_one, ← Matrix.map_mul, U.val_inv]
  simp [← RingHom.mapMatrix_apply]

/-- Conjugation by a product applies the right unit's action first. -/
theorem conjLinearOfAlgebraMap_mul_apply (U V : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    conjLinearOfAlgebraMap R (U * V) X =
      conjLinearOfAlgebraMap R U (conjLinearOfAlgebraMap R V X) := by
  rw [map_mul, mul_apply_eq_comp]

/-- The action of an invertible base matrix preserves products. -/
theorem conjLinearOfAlgebraMap_mul (U : (Matrix ι ι R)ˣ) (X Y : Matrix ι ι A) :
    conjLinearOfAlgebraMap R U (X * Y) =
      conjLinearOfAlgebraMap R U X * conjLinearOfAlgebraMap R U Y := by
  let u := Units.map (algebraMap R A).mapMatrix.toMonoidHom U
  simpa only [conjLinearOfAlgebraMap, MonoidHom.comp_apply, Units.conjLinear_apply,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.inv_eq_val_inv] using
    (smul_mul' (ConjAct.toConjAct u) X Y)

/-- Conjugation by an invertible base matrix preserves trace. -/
@[simp]
theorem trace_conjLinearOfAlgebraMap (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    (conjLinearOfAlgebraMap R U X).trace = X.trace := by
  rw [conjLinearOfAlgebraMap_apply, mul_assoc, trace_map_algebraMap_mul, mul_assoc,
    ← Matrix.map_mul, U.inv_val]
  simp [← RingHom.mapMatrix_apply]

/-- Transposing the conjugated matrix transports the action to the inverse transpose. -/
theorem transpose_conjLinearOfAlgebraMap (U : (Matrix ι ι R)ˣ) (X : Matrix ι ι A) :
    let V := (Units.opEquiv (Units.map (Matrix.transposeRingEquiv ι R).toMonoidHom U⁻¹)).unop
    (conjLinearOfAlgebraMap R U X)ᵀ = conjLinearOfAlgebraMap R V Xᵀ := by
  intro V
  have transposeVal (u : (Matrix ι ι R)ˣ) :
      ((Units.opEquiv (Units.map (Matrix.transposeRingEquiv ι R).toMonoidHom u)).unop :
        Matrix ι ι R) = (u : Matrix ι ι R)ᵀ := by
    simp only [Units.coe_unop_opEquiv, Units.coe_map, RingEquiv.toMonoidHom,
      RingHom.coe_toMonoidHom, RingEquiv.coe_toRingHom, Matrix.transposeRingEquiv_apply,
      MulOpposite.unop_op]
  have hVal : V.val = U.invᵀ := transposeVal U⁻¹
  have hInv : V.inv = U.valᵀ := by
    dsimp only [V]
    rw [Units.inv_eq_val_inv, ← MulOpposite.unop_inv, ← map_inv, ← map_inv, inv_inv]
    exact transposeVal U
  rw [conjLinearOfAlgebraMap_apply, conjLinearOfAlgebraMap_apply,
    transpose_mul_map_algebraMap, transpose_map_algebraMap_mul, hVal, hInv, mul_assoc]

end EpsilonEridani
