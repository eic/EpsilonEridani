/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.CyclePairing.Basic
public import TauCeti.RingTheory.MvPolynomial.FirstJet
import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# First jet of a weighted cycle pairing

When both weighted cycle sums vanish at the supplied weights, their pairing has zero
first jet. This makes the completed-square correction vanish to first order at a stationary
routing.
-/

public section

open Finset Graph MvPolynomial
open scoped TensorProduct

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

/-- If the weighted fundamental-cycle sums vanish, the cycle pairing has zero value
and zero first parameter derivatives at those weights. -/
theorem jetAlgebra_cyclePairingPolynomial_eq_zero {R : Type*} [CommRing R]
    [Module R M] [DecidableEq β]
    (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (x : β → R)
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q e = 0)
    (i j : (E(G) \ T : Set β)) :
    TauCeti.jetAlgebra x (cyclePairingPolynomial (o := o) hT B q i j) = 0 := by
  classical
  let P := MvPolynomial β R
  let v (k : (E(G) \ T : Set β)) (e : E(G)) := (fundamentalCycleMatrix o hT k e : R) • q e
  have hcenter (k : (E(G) \ T : Set β)) :
      (∑ e : E(G), (X e.val : P) ⊗ₜ[R] v k e) =
        ∑ e : E(G), (X e.val - C (x e) : P) ⊗ₜ[R] v k e := by
    have hconst (e : E(G)) : (C (x e) : P) ⊗ₜ[R] v k e = (1 : P) ⊗ₜ[R] (x e • v k e) := by
      rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hz : ∑ e : E(G), x e • v k e = 0 := by
      simpa only [v, smul_smul, mul_comm (x _)] using hloop k
    simp only [TensorProduct.sub_tmul, sum_sub_distrib, hconst, ← TensorProduct.tmul_sum, hz,
      TensorProduct.tmul_zero, sub_zero]
  rw [cyclePairingPolynomial_def, hcenter i, hcenter j]
  simp only [TensorProduct.tmul_eq_smul_one_tmul (S := P) (_ - _) _]
  rw [LinearMap.apply_sum_smul_sum_smul]
  simp only [LinearMap.BilinForm.baseChange_tmul, mul_one, smul_eq_mul, map_sum, map_mul, map_sub,
    TauCeti.jetAlgebra_X, TauCeti.jetAlgebra_C, add_sub_cancel_left,
    ← mul_assoc, TrivSqZeroExt.inr_mul_inr, zero_mul, sum_const_zero]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
