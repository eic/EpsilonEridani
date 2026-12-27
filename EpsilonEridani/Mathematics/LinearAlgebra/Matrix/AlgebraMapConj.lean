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
The file also gives trace identities for products with entrywise scaling and transposition.
-/

public section

namespace EpsilonEridani

open Matrix

variable {ι κ η R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Entrywise scalar multiplication by two base matrices respects matrix multiplication. -/
theorem map_smul_mul_map_smul [Fintype κ] (X : Matrix ι κ R) (Y : Matrix κ η R) (a b : A) :
    X.map (· • a) * Y.map (· • b) = (X * Y).map (· • (a * b)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, smul_mul_smul_comm, Finset.sum_smul]

/-- The trace of three matrices weighted entrywise by algebra elements factors through the
trace over the base semiring and preserves the order of the algebra elements. -/
theorem trace_mul_mul_map_smul [Fintype ι] [Fintype κ] [Fintype η]
    (X : Matrix ι κ R) (Y : Matrix κ η R) (Z : Matrix η ι R) (a b d : A) :
    (X.map (· • a) * Y.map (· • b) * Z.map (· • d)).trace =
      (X * Y * Z).trace • (a * b * d) := by
  simp only [map_smul_mul_map_smul, Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
    Finset.sum_smul]

/-- Transposing the three factors reverses their order inside the trace over a commutative
semiring. -/
theorem trace_transpose_mul_mul [Fintype ι] [Fintype κ] [Fintype η]
    (X : Matrix ι κ R) (Y : Matrix η ι R) (Z : Matrix κ η R) :
    (Xᵀ * Yᵀ * Zᵀ).trace = (X * (Z * Y)).trace := by
  rw [← transpose_mul, ← transpose_mul, trace_transpose, trace_mul_cycle']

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
  dsimp only
  simp only [conjLinearOfAlgebraMap_apply, transpose_mul_map_algebraMap,
    transpose_map_algebraMap_mul, mul_assoc, Units.inv_eq_val_inv,
    ← MulOpposite.unop_inv, ← map_inv, inv_inv, Units.coe_unop_opEquiv, Units.coe_map,
    RingEquiv.toMonoidHom, RingHom.coe_toMonoidHom, RingEquiv.coe_toRingHom,
    Matrix.transposeRingEquiv_apply, MulOpposite.unop_op]

end EpsilonEridani
