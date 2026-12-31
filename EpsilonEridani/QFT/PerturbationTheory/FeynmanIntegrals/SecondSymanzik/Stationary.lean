/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.QuadraticForm
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.RingTheory.MvPolynomial.FirstJet

/-!
# The second Symanzik polynomial at a stationary routing

On a connected graph, at a fixed routing with vanishing weighted fundamental-cycle sums,
the value and first parameter derivatives of the second Symanzik polynomial agree with
those of the weighted inverse propagator sum multiplied by the first Symanzik polynomial.
The adjugate identity applies also on faces of the parameter simplex. The vanishing
of the correction uses TauCeti's first jet algebra for multivariate polynomials.
-/

public section

open Finset Graph Matrix MvPolynomial
open scoped TensorProduct

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M] [Module ℝ M]

private theorem jetAlgebra_cyclePairingPolynomial_eq_zero [DecidableEq β]
    (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm ℝ M) (q : E(G) → M) (x : β → ℝ)
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0)
    (i j : (E(G) \ T : Set β)) :
    TauCeti.jetAlgebra x (cyclePairingPolynomial (o := o) hT B q i j) = 0 := by
  classical
  let P := MvPolynomial β ℝ
  let v (k : (E(G) \ T : Set β)) (e : E(G)) := (fundamentalCycleMatrix o hT k e : ℝ) • q e
  have hcenter (k : (E(G) \ T : Set β)) :
      (∑ e : E(G), (X e.val : P) ⊗ₜ[ℝ] v k e) =
        ∑ e : E(G), (X e.val - C (x e) : P) ⊗ₜ[ℝ] v k e := by
    have hconst (e : E(G)) : (C (x e) : P) ⊗ₜ[ℝ] v k e = (1 : P) ⊗ₜ[ℝ] (x e • v k e) := by
      rw [← TensorProduct.smul_tmul (x e) (1 : P) (v k e)]
      have hc : x e • (1 : MvPolynomial β ℝ) = C (x e) := by
        rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
      rw [hc]
    have hz : ∑ e : E(G), x e • v k e = 0 := by
      simpa only [v, smul_smul, mul_comm (x _)] using hloop k
    simp only [TensorProduct.sub_tmul, sum_sub_distrib, hconst, ← TensorProduct.tmul_sum, hz,
      TensorProduct.tmul_zero, sub_zero]
  have hpair (w : E(G) → P) :
      B.baseChange P (∑ e, w e ⊗ₜ[ℝ] v i e) (∑ f, w f ⊗ₜ[ℝ] v j f) =
        ∑ e, ∑ f, w e * w f * C (B (v i e) (v j f)) := by
    simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => mul_comm ..
  have heq : cyclePairingPolynomial (o := o) hT B q i j =
      ∑ e : E(G), ∑ f : E(G), (X e.val - C (x e)) * (X f.val - C (x f)) *
        C (B (v i e) (v j f)) := by
    rw [← hpair, ← hcenter, ← hcenter, hpair]
    rw [cyclePairingPolynomial]
  simp only [heq, map_sum, map_mul, map_sub, TauCeti.jetAlgebra_X, TauCeti.jetAlgebra_C,
    add_sub_cancel_left, TrivSqZeroExt.inr_mul_inr, zero_mul, sum_const_zero]

variable [Fintype L]

/-- On a connected graph, at a fixed routing with vanishing weighted fundamental-cycle sums,
the value and first parameter derivatives of `F` agree with those of `U` times the sum of the
weighted inverse propagators in the sign convention of `F`. This holds also on the boundary
of the parameter simplex. -/
theorem eval_symanzikF_and_eval_pderiv_eq_of_sum_smul_eq_zero (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) (m x : β → ℝ)
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    let S := symanzikU ℝ G * ∑ e : E(G), X e.val * C (Q (q e) + m e ^ 2)
    eval x (symanzikF G Q a p m) = eval x S ∧
      ∀ e : β, eval x (pderiv e (symanzikF G Q a p m)) = eval x (pderiv e S) := by
  classical
  let R := ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT)
    (fun e => X e.val : E(G) → MvPolynomial β ℝ)).adjugate i j *
      cyclePairingPolynomial (o := o) hT (QuadraticMap.associated Q) q i j
  have hjet : TauCeti.jetAlgebra x R = 0 := by
    simp only [R, map_sum, map_mul, jetAlgebra_cyclePairingPolynomial_eq_zero hT _ q x hloop,
      mul_zero, sum_const_zero]
  obtain ⟨hR, hRd⟩ := (TauCeti.jetAlgebra_eq_zero_iff x R).mp hjet
  have hF : symanzikF G Q a p m =
      symanzikU ℝ G * (∑ e : E(G), X e.val * C (Q (q e) + m e ^ 2)) - R := by
    rw [symanzikF_def, symanzikF₀_eq_mul_sub_cyclePairingPolynomial hG hT hq, sub_add_eq_add_sub,
      ← mul_add, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← sum_add_distrib]
    simp only [R, map_add, mul_add, mul_comm (C (_ ^ 2))]
  simp only [hF, map_sub, hR, hRd, sub_zero, true_and, implies_true]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
