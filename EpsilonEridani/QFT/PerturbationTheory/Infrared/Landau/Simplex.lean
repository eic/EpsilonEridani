/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.Equivalence
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import EpsilonEridani.Mathematics.Analysis.Convex.StdSimplex.Rescaling

/-!
# Landau solutions on the edge simplex

Physical momentum-form solutions have a unique positive representative on the edge simplex.
At simplex weights with nonzero first Symanzik polynomial, the parametric equations characterize
the existence of a unique physical routing.
-/

public section

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {o : G.Orientation}
  [Fintype L] [Fintype E(G)] [DecidableEq V(G)] [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {a : L → V(G)} {p : L → M}

/-- The multipliers of a physical Landau solution have a unique positive rescaling on the edge
simplex, and the same routing solves the physical Landau equations at those weights. -/
theorem IsPhysicalLandauSolution.existsUnique_simplex_rescaling
    {m x : E(G) → ℝ} {q : E(G) → M} (h : IsPhysicalLandauSolution o Q m a p x q) :
    ∃! y : E(G) → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • x) ∧ y ∈ TauCeti.simplex E(G) ∧
      IsPhysicalLandauSolution o Q m a p y q := by
  obtain ⟨hpos, hsimplex⟩ := sum_pos_and_smul_mem_simplex_iff h.nonneg h.toIsLandauSolution.ne_zero
  simp only [← TauCeti.simplex_def] at hsimplex
  let t := (∑ e, x e)⁻¹
  have ht : 0 < t := inv_pos.mpr hpos
  refine ⟨t • x, ⟨⟨t, ht, rfl⟩, (hsimplex t).mpr rfl, h.smul ht⟩, ?_⟩
  rintro y ⟨⟨s, _, rfl⟩, hy, _⟩
  rw [(hsimplex s).mp hy]

/-- At first-type weights on the edge simplex, the parametric equations hold exactly when
there is a unique physical momentum-form solution with the same weights. -/
theorem isParametricLandauSolution_iff_existsUnique_isPhysicalLandauSolution
    (o : G.Orientation) (hG : G.Connected) (hp : ∑ l, p l = 0)
    {m y : E(G) → ℝ} (hy : y ∈ TauCeti.simplex E(G))
    (hU : eval (Function.extend Subtype.val y 0) (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q (Function.extend Subtype.val m 0) a p
        (Function.extend Subtype.val y 0) ↔
      ∃! q, IsPhysicalLandauSolution o Q m a p y q := by
  have hrestrict (w : E(G) → ℝ) :
      Function.extend Subtype.val w 0 ∘ (Subtype.val : E(G) → β) = w :=
    funext fun e => Subtype.val_injective.extend_apply w 0 e
  have hequiv := isParametricLandauSolution_iff_existsUnique_isLandauSolution
    (Q := Q) (m := Function.extend Subtype.val m 0) (a := a) o hG hp hU
  rw [hrestrict m, hrestrict y] at hequiv
  rw [hequiv]
  have hphysical (q : E(G) → M) :
      IsLandauSolution o Q m a p y q ↔ IsPhysicalLandauSolution o Q m a p y q :=
    ⟨fun h => ⟨h, (TauCeti.mem_simplex_iff.mp hy).1⟩, fun h => h.toIsLandauSolution⟩
  simp only [hphysical]

end EpsilonEridani.QFT.PerturbationTheory.Infrared
