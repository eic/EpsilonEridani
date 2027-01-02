/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex

/-!
# Landau solutions on the edge simplex

Positive rescaling gives a unique representative of each physical momentum-form solution
on the closed edge simplex and preserves zero multipliers. TauCeti's `normalizeWeights` gives
this representative.
-/

public section

open Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

variable {α β L M : Type*} {G : Graph α β} {o : G.Orientation}
  [Fintype L] [Fintype E(G)] [DecidableEq V(G)] [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {a : L → V(G)} {p : L → M}

/-- The multipliers of a physical Landau solution have a unique positive rescaling on the edge
simplex, and the same routing solves the physical Landau equations at those weights. -/
theorem IsPhysicalLandauSolution.existsUnique_simplex_rescaling
    {m x : E(G) → ℝ} {q : E(G) → M} (h : IsPhysicalLandauSolution o Q m a p x q) :
    ∃! y : E(G) → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • x) ∧ y ∈ TauCeti.simplex E(G) ∧
      IsPhysicalLandauSolution o Q m a p y q := by
  have hpos := (Fintype.sum_pos_iff_of_nonneg h.nonneg).2
    (lt_of_le_of_ne h.nonneg h.toIsLandauSolution.ne_zero.symm)
  have ht : 0 < (∑ e, x e)⁻¹ := inv_pos.mpr hpos
  have hnormalize : TauCeti.normalizeWeights x = (∑ e, x e)⁻¹ • x := by
    funext e
    simp only [TauCeti.normalizeWeights_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨TauCeti.normalizeWeights x,
    ⟨⟨_, ht, hnormalize⟩, TauCeti.normalizeWeights_mem_simplex h.nonneg hpos.ne', ?_⟩, ?_⟩
  · rw [hnormalize]
    exact h.smul ht
  · rintro y ⟨⟨s, hs, rfl⟩, hy, _⟩
    calc
      s • x = TauCeti.normalizeWeights (s • x) := by
        funext e
        simp only [TauCeti.normalizeWeights_apply, (TauCeti.mem_simplex_iff.mp hy).2, div_one]
      _ = TauCeti.normalizeWeights x := by
        simpa only [Pi.smul_def, smul_eq_mul] using
          TauCeti.normalizeWeights_const_mul (x := x) hs.ne'

end EpsilonEridani.QFT.PerturbationTheory.Infrared
