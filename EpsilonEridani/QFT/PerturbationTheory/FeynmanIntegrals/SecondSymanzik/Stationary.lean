/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.QuadraticForm
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# The value and first derivatives of the second Symanzik polynomial

At a routing whose weighted momenta sum to zero around the fundamental cycles, the
completion-of-the-square correction vanishes to first order in the edge weights.
Clearing the denominator with the adjugate extends the identity to weights on the
boundary of the parameter simplex, where some weights may be zero.

The completed square is `eval_symanzikF₀_div_eval_symanzikU`, following Bogner and Weinzierl,
*Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010), §§3–4.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M] [Module ℝ M]

private noncomputable def cyclePairing (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm ℝ M) (q : E(G) → M) (i j : (E(G) \ T : Set β)) :
    MvPolynomial β ℝ :=
  ∑ e : E(G), ∑ f : E(G), X e.val * X f.val *
    C (B ((fundamentalCycleMatrix o hT i e : ℝ) • q e)
      ((fundamentalCycleMatrix o hT j f : ℝ) • q f))

private theorem eval_cyclePairing (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm ℝ M) (q : E(G) → M) (x : β → ℝ) (i j : (E(G) \ T : Set β)) :
    eval x (cyclePairing (o := o) hT B q i j) =
      B (∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e)
        (∑ e, (fundamentalCycleMatrix o hT j e * x e : ℝ) • q e) := by
  rw [B.apply_sum_smul_sum_smul]
  simp only [cyclePairing, map_sum, map_mul, eval_X, eval_C,
    map_smul, smul_eq_mul, LinearMap.smul_apply]
  exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring

private theorem eval_pderiv_cyclePairing_eq_zero (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm ℝ M) (q : E(G) → M) (x : β → ℝ)
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0)
    (i j : (E(G) \ T : Set β)) (k : β) :
    eval x (pderiv k (cyclePairing (o := o) hT B q i j)) = 0 := by
  classical
  have hleft (e : E(G)) : ∑ f : E(G), x f *
      B ((fundamentalCycleMatrix o hT i e : ℝ) • q e)
        ((fundamentalCycleMatrix o hT j f : ℝ) • q f) = 0 := by
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, smul_smul, mul_comm (x _), hloop, map_zero]
  have hright (f : E(G)) : ∑ e : E(G), x e *
      B ((fundamentalCycleMatrix o hT i e : ℝ) • q e)
        ((fundamentalCycleMatrix o hT j f : ℝ) • q f) = 0 := by
    simp_rw [← smul_eq_mul, ← LinearMap.map_smul₂, ← LinearMap.sum_apply, ← map_sum,
      smul_smul, mul_comm (x _), hloop]
    simp
  let d (e : β) := eval x (pderiv k (X e))
  calc
    _ = ∑ e : E(G), ∑ f : E(G),
        ((d e * (x f * B ((fundamentalCycleMatrix o hT i e : ℝ) • q e)
          ((fundamentalCycleMatrix o hT j f : ℝ) • q f))) +
        (d f * (x e * B ((fundamentalCycleMatrix o hT i e : ℝ) • q e)
          ((fundamentalCycleMatrix o hT j f : ℝ) • q f)))) := by
      simp only [cyclePairing, map_sum]
      refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_add,
        map_add, map_mul, eval_X, eval_C, d]
      ring
    _ = 0 := by
      simp only [sum_add_distrib]
      conv_lhs =>
        congr
        · skip
        · rw [sum_comm]
      simp only [← mul_sum, hleft, hright, mul_zero, sum_const_zero, add_zero]

variable [Finite V(G)] [Fintype L]

open Classical in
private theorem symanzikF₀_eq_mul_sub_cyclePairing [Fintype (E(G) \ T : Set β)] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) :
    symanzikF₀ G Q a p =
      symanzikU ℝ G * (∑ e : E(G), X e.val * C (Q (q e))) -
        ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT)
          (fun e => X e.val : E(G) → MvPolynomial β ℝ)).adjugate i j *
            cyclePairing (o := o) hT (QuadraticMap.associated Q) q i j := by
  classical
  refine MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ))
    (fun _ => Set.Ioi_infinite _) fun x hx => ?_
  have hpos (e : β) : 0 < x e := hx e (Set.mem_univ _)
  let A := loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)
  have hA : 0 < A.det := (posDef_loopMatrix_fundamentalCycleMatrix o hT
    (fun e => hpos e)).det_pos
  have hU : eval x (symanzikU ℝ G) = A.det :=
    (det_loopMatrix_eq_eval_symanzikU o hT x).symm
  have heval : (loopMatrix (fundamentalCycleMatrix o hT)
      (fun e => X e.val : E(G) → MvPolynomial β ℝ)).map (eval x) = A := by
    ext i j
    simp only [Matrix.map_apply, A, loopMatrix_apply, map_sum, map_mul, map_intCast,
      eval_X, Function.comp_apply]
  have hinv (i j) : A.det * A⁻¹ i j = A.adjugate i j := by
    rw [Matrix.nonsing_inv_apply A hA.ne'.isUnit, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, Units.val_inv_eq_inv_val, IsUnit.unit_spec, mul_inv_cancel₀ hA.ne', one_mul]
  have hU₀ : eval x (symanzikU ℝ G) ≠ 0 := hU.trans_ne hA.ne'
  have h := (div_eq_iff hU₀).mp
    (eval_symanzikF₀_div_eval_symanzikU hG hT hq Q (fun e _ => (hpos e).ne') hU₀)
  have hadj (i j) : eval x ((loopMatrix (fundamentalCycleMatrix o hT)
      (fun e => X e.val : E(G) → MvPolynomial β ℝ)).adjugate i j) = A.adjugate i j := by
    have hm := (RingHom.map_adjugate (eval x) _).trans (congrArg Matrix.adjugate heval)
    exact congrFun (congrFun hm i) j
  simp only [map_sub, map_mul (eval x), map_sum (eval x), eval_X, eval_C, hadj,
    eval_cyclePairing]
  rw [h, hU, mul_comm _ A.det, mul_sub]
  congr 1
  simp only [mul_sum, ← mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (· * _) (hinv i j)

/-- At a stationary routing the value and the first parameter derivatives of `F` agree with
those of `U` times the sum of the weighted inverse propagators in the sign convention of `F`.
This holds even on the boundary of the parameter simplex. -/
theorem eval_symanzikF_and_pderiv_eq_of_cycleSum_eq_zero (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) (m x : β → ℝ)
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    let S := symanzikU ℝ G * ∑ e : E(G), X e.val * C (Q (q e) + m e ^ 2)
    eval x (symanzikF G Q a p m) = eval x S ∧
      ∀ e : β, eval x (pderiv e (symanzikF G Q a p m)) = eval x (pderiv e S) := by
  classical
  let R := ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT)
    (fun e => X e.val : E(G) → MvPolynomial β ℝ)).adjugate i j *
      cyclePairing (o := o) hT (QuadraticMap.associated Q) q i j
  have hR : eval x R = 0 := by
    simp only [R, map_sum, map_mul, eval_cyclePairing, hloop, map_zero, mul_zero, sum_const_zero]
  have hRd (e : β) : eval x (pderiv e R) = 0 := by
    simp only [R, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      eval_cyclePairing, hloop, map_zero,
      eval_pderiv_cyclePairing_eq_zero hT _ q x hloop, mul_zero, zero_mul, add_zero, sum_const_zero]
  have hF : symanzikF G Q a p m =
      symanzikU ℝ G * (∑ e : E(G), X e.val * C (Q (q e) + m e ^ 2)) - R := by
    rw [symanzikF_def, symanzikF₀_eq_mul_sub_cyclePairing hG hT hq, sub_add_eq_add_sub,
      ← mul_add, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← sum_add_distrib]
    simp only [R, map_add, mul_add, mul_comm (C (_ ^ 2))]
  simp only [hF, map_sub, hR, hRd, sub_zero, true_and, implies_true]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
