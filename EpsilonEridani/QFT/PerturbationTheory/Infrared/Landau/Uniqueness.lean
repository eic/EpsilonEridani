/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.WeightedCycles
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Rescaling

/-!
# Uniqueness for the momentum-form Landau equations

At fixed weights where the first Symanzik polynomial evaluates to a nonzero value, the
weighted cycle equations determine the routing independently of the mass-shell equations.
-/

public section

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)]
  {o : G.Orientation} [AddCommGroup M] [Module ℝ M] [Fintype L]
  {Q Q' : QuadraticForm ℝ M} {m m' : E(G) → ℝ} {a : L → V(G)} {p : L → M}
  {x : β → ℝ} {q r : E(G) → M}

/-- At fixed external momenta and weights with `U ≠ 0`, two momentum-form Landau solutions
have the same routing, even if they use different masses or momentum quadratics. -/
theorem IsLandauSolution.eq_of_eval_symanzikU_ne_zero
    (hq : IsLandauSolution o Q m a p (x ∘ Subtype.val) q)
    (hr : IsLandauSolution o Q' m' a p (x ∘ Subtype.val) r)
    (hU : eval x (symanzikU ℝ G) ≠ 0) : q = r := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have huniq := existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero hT
    ⟨q, hq.mem_momentumRoutings⟩ hU.isUnit
  exact huniq.unique
    ⟨hq.mem_momentumRoutings, ((isLandauSolution_iff_fundamentalCycleMatrix hT).mp hq).2.2.2⟩
    ⟨hr.mem_momentumRoutings, ((isLandauSolution_iff_fundamentalCycleMatrix hT).mp hr).2.2.2⟩

/-- Rescaling first-type Landau weights by a common nonzero factor preserves the unique
momentum-form routing. -/
theorem IsLandauSolution.smul_iff_eq_of_eval_symanzikU_ne_zero
    (h : IsLandauSolution o Q m a p (x ∘ Subtype.val) q)
    (hU : eval x (symanzikU ℝ G) ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    IsLandauSolution o Q m a p ((t • x) ∘ Subtype.val) r ↔ r = q := by
  have hscaled : IsLandauSolution o Q m a p ((t • x) ∘ Subtype.val) q := by
    rw [Pi.smul_comp]
    exact h.smul ht
  exact ⟨fun hr => hr.eq_of_eval_symanzikU_ne_zero hscaled
    (((eval_symanzikU_smul_eq_zero_iff ht).not).mpr hU), fun hr => hr.symm ▸ hscaled⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared
