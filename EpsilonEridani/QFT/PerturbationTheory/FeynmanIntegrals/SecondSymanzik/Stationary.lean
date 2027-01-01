/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.QuadraticForm
public import Mathlib.Algebra.MvPolynomial.PDeriv
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.CyclePairing.FirstJet

/-!
# The second Symanzik polynomial at a stationary routing

On a connected graph, at a fixed routing with vanishing weighted fundamental-cycle sums,
the value and first parameter derivatives of the second Symanzik polynomial agree with
those of the weighted inverse propagator sum multiplied by the first Symanzik polynomial.
This holds at all weights, including on faces of the parameter simplex. Where the first Symanzik
polynomial is nonzero, the identity relates the parametric Landau equations to mass-shell
conditions at the stationary routing. The completed-square polynomial identity
`symanzikF₀_eq_mul_sub_completedSquareCorrection` uses the Symanzik convention of
C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010), §§3–4.
The first-order vanishing of the completed-square correction uses TauCeti's first jet algebra.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

variable [Fintype L] [Module ℝ M]

/-- On a connected graph, at a fixed routing with vanishing weighted fundamental-cycle sums,
the value and first parameter derivatives of `F` agree with those of `U` times the sum of the
weighted inverse propagators in the sign convention of `F`. This holds also on the boundary
of the parameter simplex. -/
theorem eval_symanzikF_and_eval_pderiv_eq_of_sum_smul_eq_zero (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) (m x : β → ℝ)
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    let s := ∑ e : E(G), x e * (Q (q e) + m e ^ 2)
    eval x (symanzikF G Q a p m) = eval x (symanzikU ℝ G) * s ∧
      ∀ e : E(G), eval x (pderiv e.val (symanzikF G Q a p m)) =
        eval x (pderiv e.val (symanzikU ℝ G)) * s +
          eval x (symanzikU ℝ G) * (Q (q e) + m e ^ 2) := by
  classical
  let P : MvPolynomial β ℝ := ∑ e : E(G), X e.val * C (Q (q e) + m e ^ 2)
  have hP : eval x P = ∑ e : E(G), x e * (Q (q e) + m e ^ 2) := by
    simp only [P, map_sum, map_mul, eval_X, eval_C]
  have hPd (e : E(G)) : eval x (pderiv e.val P) = Q (q e) + m e ^ 2 := by
    simp only [P, map_sum, pderiv_mul, pderiv_C, mul_zero, add_zero, pderiv_X, Pi.single_apply,
      Subtype.val_inj, eval_C, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  let R := completedSquareCorrection (o := o) hT Q q
  have hjet : TauCeti.jetAlgebra x R = 0 := by
    have hpair (i j : (E(G) \ T : Set β)) :=
      jetAlgebra_cyclePairingPolynomial_eq_zero (fundamentalCycleMatrix o hT)
        (QuadraticMap.associated Q) q x i j (hloop i) (hloop j)
    simp only [R, completedSquareCorrection_eq_sum, map_sum, map_mul, hpair, mul_zero,
      sum_const_zero]
  obtain ⟨hR, hRd⟩ := (TauCeti.jetAlgebra_eq_zero_iff x R).mp hjet
  have hF : symanzikF G Q a p m =
      symanzikU ℝ G * P - R := by
    dsimp only [P]
    rw [symanzikF_def, symanzikF₀_eq_mul_sub_completedSquareCorrection hG hT hq,
      sub_add_eq_add_sub, ← mul_add, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
      ← sum_add_distrib]
    simp only [R, map_add, mul_add, mul_comm (C (_ ^ 2))]
  simp only [hF, map_sub, hR, hRd, sub_zero, pderiv_mul, map_add, map_mul, hP, hPd,
    true_and, implies_true]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
