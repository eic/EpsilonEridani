/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.QuadraticForm
public import TauCeti.RingTheory.MvPolynomial.FirstJet
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.MatrixExtensions
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.WeightedRowPairing.FirstJet
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# The second Symanzik polynomial at a stationary routing

On a connected graph, at a fixed routing with vanishing weighted fundamental-cycle sums,
the value and first parameter derivatives of the second Symanzik polynomial agree with
those of the weighted sum `∑ e, x e * (Q (q e) + m e ^ 2)` multiplied by the first Symanzik
polynomial. The derivatives are with respect to the edge parameters, holding the routing fixed.
This holds at all weights, including on faces of the parameter simplex. Where the first Symanzik
polynomial is nonzero, the identity relates the parametric Landau equations to mass-shell
conditions at the stationary routing. The completed-square polynomial identity
`symanzikF₀_eq_mul_sub_completedSquareCorrection` uses the Symanzik convention of
C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010),
§2, equations (6) and (8)–(9).
The weighted kinetic and mass terms use Mathlib's `Matrix.toMvPolynomial` and TauCeti's
`Matrix.pderiv_toMvPolynomial`. The first-order vanishing of the completed-square correction
uses TauCeti's first jet algebra.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation}

section Correction

variable {R : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The completed-square correction and its first parameter derivatives vanish when all
weighted fundamental-cycle sums vanish at the supplied weights. -/
theorem jetAlgebra_completedSquareCorrection_eq_zero (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (x : β → R) [DecidableEq β]
    (hloop : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q e = 0) :
    TauCeti.jetAlgebra x (completedSquareCorrection o hT B q) = 0 := by
  classical
  let := Fintype.ofFinite (E(G) \ T : Set β)
  let A := (fundamentalCycleMatrix o hT).map (Int.castRingHom R)
  have hcycle (i : (E(G) \ T : Set β)) : ∑ e : E(G), (A i e * x e) • q e = 0 := by
    simpa only [A, Matrix.map_apply, Int.coe_castRingHom] using hloop i
  have hpair (i j : (E(G) \ T : Set β)) :=
    A.jetAlgebra_weightedRowPairingPolynomial_eq_zero Subtype.val
      B q x i j (hcycle i) (hcycle j)
  dsimp only [A] at hpair
  simp only [completedSquareCorrection_eq_sum, map_sum, map_mul, hpair, mul_zero, sum_const_zero]

end Correction

variable [Fintype L] [AddCommGroup M] [Module ℝ M]

/-- On a connected graph, at a fixed routing with vanishing weighted fundamental-cycle sums,
the value and first parameter derivatives of `F` agree with those of `U` times the sum
`∑ e, x e * (Q (q e) + m e ^ 2)`. This holds also on the boundary of the parameter simplex. -/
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
  let P := rename Subtype.val
    (Matrix.toMvPolynomial (replicateRow Unit fun e : E(G) => Q (q e) + m e ^ 2) ())
  have hP : eval x P = ∑ e : E(G), x e * (Q (q e) + m e ^ 2) := by
    simp only [P, eval_rename_toMvPolynomial_eq_sum, replicateRow_apply]
  have hPd (e : E(G)) : eval x (pderiv e.val P) = Q (q e) + m e ^ 2 := by
    dsimp only [P]
    rw [pderiv_rename Subtype.val_injective, pderiv_toMvPolynomial, rename_C,
      eval_C, replicateRow_apply]
  let R := completedSquareCorrection o hT (QuadraticMap.associated Q) q
  obtain ⟨hR, hRd⟩ := (TauCeti.jetAlgebra_eq_zero_iff x R).mp
    (jetAlgebra_completedSquareCorrection_eq_zero hT (QuadraticMap.associated Q) q x hloop)
  have hF : symanzikF G Q a p m =
      symanzikU ℝ G * P - R := by
    dsimp only [P, R]
    rw [symanzikF_def, symanzikF₀_eq_mul_sub_completedSquareCorrection hG hT hq,
      sub_add_eq_add_sub, ← mul_add, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    have hadd : (fun e : E(G) => Q (q e) + m e ^ 2) =
        (fun e => Q (q e)) + (fun e : E(G) => m e ^ 2) := rfl
    rw [hadd, replicateRow_add, toMvPolynomial_add]
    have hmass : rename Subtype.val
        (Matrix.toMvPolynomial (replicateRow Unit fun e : E(G) => m e ^ 2) ()) =
        ∑ e : E(G), C (m e ^ 2) * X e.val := by
      simp only [toMvPolynomial_eq_sum_smul_X, MvPolynomial.smul_eq_C_mul, map_sum, map_mul,
        rename_C, rename_X, replicateRow_apply]
    simp only [Pi.add_apply, map_add, hmass]
  simp only [hF, map_sub, hR, hRd, sub_zero, pderiv_mul, map_add, map_mul, hP, hPd,
    true_and, implies_true]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
