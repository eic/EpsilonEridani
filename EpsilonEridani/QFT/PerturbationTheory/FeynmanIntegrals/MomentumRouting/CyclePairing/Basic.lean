/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Weighted cycle-pairing polynomials

Pairing two weighted fundamental-cycle sums by a bilinear form gives a polynomial in the
edge weights. Evaluation recovers the pairing used in the loop completed square.
-/

public section

open Finset Graph MvPolynomial
open scoped TensorProduct

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

variable {R : Type*} [CommRing R] [Module R M]

/-- Pair two weighted fundamental-cycle sums of a fixed routing using a bilinear form,
with the edge weights treated as polynomial variables. -/
noncomputable def cyclePairingPolynomial (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (i j : (E(G) \ T : Set β)) :
    MvPolynomial β R :=
  B.baseChange (MvPolynomial β R)
    (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT i e : R) • q e))
    (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT j e : R) • q e))

/-- The cycle pairing is the base-changed bilinear form applied to the two tensor sums. -/
theorem cyclePairingPolynomial_def (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (i j : (E(G) \ T : Set β)) :
    cyclePairingPolynomial (o := o) hT B q i j =
      B.baseChange (MvPolynomial β R)
        (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT i e : R) • q e))
        (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT j e : R) • q e)) := by
  unfold cyclePairingPolynomial
  rfl

/-- Evaluating the cycle-pairing polynomial pairs the cycle sums at the supplied weights. -/
@[simp]
theorem eval_cyclePairingPolynomial (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (x : β → R) (i j : (E(G) \ T : Set β)) :
    eval x (cyclePairingPolynomial (o := o) hT B q i j) =
      B (∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q e)
        (∑ e, (fundamentalCycleMatrix o hT j e * x e : R) • q e) := by
  rw [← MvPolynomial.aeval_eq_eval, cyclePairingPolynomial_def,
    ← LinearMap.BilinForm.baseChange_rTensor_rTensor (aeval x),
    LinearMap.BilinForm.baseChange_self_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, aeval_X,
    TensorProduct.lid_tmul, smul_smul, mul_comm (x _)]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
