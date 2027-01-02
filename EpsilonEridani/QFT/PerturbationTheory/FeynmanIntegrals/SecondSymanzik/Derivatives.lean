/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.EvalExtensions
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Parameter derivatives of the second Symanzik polynomial

The derivatives depend only on weights on edges of the graph. This allows extending or
restricting the weight vector when writing the parametric Landau equations.
-/

public section

open Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype L] [Finite E(G)]
  [AddCommGroup M] [Module ℝ M]

/-- Evaluation of any partial derivative of the second Symanzik polynomial depends only
on the graph's edge weights. -/
theorem eval_pderiv_symanzikF_congr (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m : β → ℝ) (e : β) {x x' : β → ℝ} (hx : Set.EqOn x x' E(G)) :
    eval x (pderiv e (symanzikF G Q a p m)) = eval x' (pderiv e (symanzikF G Q a p m)) :=
  (pderiv e (symanzikF G Q a p m)).eval_congr_vars fun _ hi =>
    hx (vars_symanzikF_subset_edgeSet Q a p m (vars_pderiv_subset _ _ hi))

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
