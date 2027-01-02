/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.ParametricForm
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Rescaling parametric Landau solutions

The parametric equations are homogeneous, so they hold at every nonzero rescaling of
a projective solution. The proof uses TauCeti's `MvPolynomial.IsHomogeneous.eval_smul_ne_zero_iff`.
-/

public section

open Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype L] [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {m : β → ℝ} {a : L → V(G)} {p : L → M} {x : β → ℝ}

/-- The projective equations are invariant under a common nonzero rescaling
of the multipliers. A nonnegative solution can be normalized to the simplex by dividing
by the positive sum of its edge weights. -/
@[simp]
theorem isParametricLandauSolution_smul_iff {t : ℝ} (ht : t ≠ 0) :
    IsParametricLandauSolution Q m a p (t • x) ↔ IsParametricLandauSolution Q m a p x := by
  by_cases hfin : Finite E(G)
  · let := hfin
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hF := symanzikF_isHomogeneous_of_isSpanningForest hT (-Q) a p m
    have hd (e : β) := hF.pderiv (i := e)
    have hderiv (e : E(G)) : eval (t • x) (pderiv e.val (symanzikF G (-Q) a p m)) = 0 ↔
        eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 :=
      not_iff_not.mp ((hd e.val).eval_smul_ne_zero_iff ht x)
    simp only [isParametricLandauSolution_iff, Pi.smul_comp, smul_ne_zero_iff_right ht,
      hderiv, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff_left ht]
  · simp only [isParametricLandauSolution_def, hfin, false_and]

end EpsilonEridani.QFT.PerturbationTheory.Infrared
