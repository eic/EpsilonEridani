/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Stationary

/-!
# Uniqueness for the momentum-form Landau equations

At fixed weights with nonzero first Symanzik polynomial, the weighted cycle equations
determine the routing, independently of the mass-shell equations.
-/

public section

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M] [Module ℝ M] [Fintype L]
  {Q Q' : QuadraticForm ℝ M} {m m' : E(G) → ℝ} {a : L → V(G)} {p : L → M}
  {x : β → ℝ} {q r : E(G) → M}

/-- A momentum-form Landau solution satisfies the scalar-weighted fundamental-cycle equations. -/
theorem IsLandauSolution.sum_smul_fundamentalCycleMatrix_eq_zero {w : E(G) → ℝ}
    (h : IsLandauSolution o Q m a p w q) (hT : G.IsSpanningForest T)
    (i : (E(G) \ T : Set β)) :
    ∑ e, (fundamentalCycleMatrix o hT i e * w e : ℝ) • q e = 0 := by
  simpa only [← Int.cast_smul_eq_zsmul ℝ, smul_smul] using
    ((isLandauSolution_iff_fundamentalCycleMatrix hT).mp h).2.2.2 i

/-- At fixed external momenta and weights with `U ≠ 0`, two momentum-form Landau solutions
have the same routing, even if they use different masses or momentum quadratics. -/
theorem IsLandauSolution.eq_of_eval_symanzikU_ne_zero
    (hq : IsLandauSolution o Q m a p (x ∘ Subtype.val) q)
    (hr : IsLandauSolution o Q' m' a p (x ∘ Subtype.val) r)
    (hU : eval x (symanzikU ℝ G) ≠ 0) : q = r := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have huniq := existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero hT
    ⟨q, hq.mem_momentumRoutings⟩ hU.isUnit
  exact huniq.unique ⟨hq.mem_momentumRoutings, hq.sum_smul_fundamentalCycleMatrix_eq_zero hT⟩
    ⟨hr.mem_momentumRoutings, hr.sum_smul_fundamentalCycleMatrix_eq_zero hT⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared
