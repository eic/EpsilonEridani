/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Weighted cycle-pairing polynomials

Pairing two weighted sums determined by rows of a cycle matrix gives a polynomial in the
edge weights. Evaluation recovers the pairing used in the loop completed square.
-/

public section

open Finset Graph MvPolynomial
open scoped TensorProduct

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β ι M : Type*} {G : Graph α β} [Fintype E(G)] [AddCommGroup M]

variable {R : Type*} [CommRing R] [Module R M]

/-- Pair the weighted momentum sums for rows `i` and `j` of the coefficient matrix `A`
using a bilinear form, with the edge weights treated as polynomial variables. -/
noncomputable def cyclePairingPolynomial (A : Matrix ι E(G) ℤ)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (i j : ι) :
    MvPolynomial β R :=
  B.baseChange (MvPolynomial β R)
    (∑ e : E(G), X e.val ⊗ₜ[R] ((A i e : R) • q e))
    (∑ e : E(G), X e.val ⊗ₜ[R] ((A j e : R) • q e))

/-- The cycle pairing is the base-changed bilinear form applied to the two tensor sums. -/
theorem cyclePairingPolynomial_def (A : Matrix ι E(G) ℤ)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (i j : ι) :
    cyclePairingPolynomial A B q i j =
      B.baseChange (MvPolynomial β R)
        (∑ e : E(G), X e.val ⊗ₜ[R] ((A i e : R) • q e))
        (∑ e : E(G), X e.val ⊗ₜ[R] ((A j e : R) • q e)) := by
  unfold cyclePairingPolynomial
  rfl

/-- Evaluating the cycle-pairing polynomial pairs the cycle sums at the supplied weights. -/
@[simp]
theorem eval_cyclePairingPolynomial (A : Matrix ι E(G) ℤ)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (x : β → R) (i j : ι) :
    eval x (cyclePairingPolynomial A B q i j) =
      B (∑ e, (A i e * x e : R) • q e)
        (∑ e, (A j e * x e : R) • q e) := by
  rw [← MvPolynomial.aeval_eq_eval, cyclePairingPolynomial_def,
    ← LinearMap.BilinForm.baseChange_rTensor_rTensor (aeval x),
    LinearMap.BilinForm.baseChange_self_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, aeval_X,
    TensorProduct.lid_tmul, smul_smul, mul_comm (x _)]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
