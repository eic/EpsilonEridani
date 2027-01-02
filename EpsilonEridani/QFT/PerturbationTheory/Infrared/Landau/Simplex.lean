/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.Equivalence
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.Rescaling

/-!
# Landau solutions on the edge simplex

Positive rescaling gives a unique representative of each physical momentum-form solution
on the closed edge simplex and preserves zero multipliers. TauCeti's `normalizeWeights` gives
this representative. At a first-type simplex representative the parametric equations at any
positive rescaling are equivalent to the existence of a unique physical routing on the simplex.
-/

public section

open Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {o : G.Orientation}
  [Fintype L] [Fintype E(G)] [DecidableEq V(G)] [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {a : L → V(G)} {p : L → M}

/-- At first-type simplex weights `y`, the parametric equations at any positive rescaling of
their zero extension hold exactly when there is a unique physical routing at `y`. -/
theorem isParametricLandauSolution_smul_iff_existsUnique_isPhysicalLandauSolution_of_mem_simplex
    (o : G.Orientation) (hG : G.Connected) (hp : ∑ l, p l = 0)
    {m y : E(G) → ℝ} (hy : y ∈ TauCeti.simplex E(G)) {t : ℝ} (ht : 0 < t)
    (hU : eval (Function.extend Subtype.val y 0) (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q (Function.extend Subtype.val m 0) a p
        (t • Function.extend Subtype.val y 0) ↔
      ∃! q, IsPhysicalLandauSolution o Q m a p y q :=
  (isParametricLandauSolution_smul_iff ht.ne').trans
    (isParametricLandauSolution_iff_existsUnique_isPhysicalLandauSolution o hG hp
      (TauCeti.mem_simplex_iff.mp hy).1 hU)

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
