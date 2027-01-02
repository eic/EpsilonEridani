/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Positive rescaling to the probability simplex

A nonzero vector of nonnegative weights meets the probability simplex at a unique scale.
-/

public section

open Convexity

namespace EpsilonEridani

/-- A nonzero nonnegative weight vector has positive total weight, and its multiples lie on
the probability simplex exactly at the scale given by the inverse total weight. -/
theorem sum_pos_and_smul_mem_simplex_iff {ι K : Type*} [Fintype ι] [DivisionSemiring K]
    [LinearOrder K] [IsStrictOrderedRing K] {w : ι → K}
    (hw : 0 ≤ w) (hne : w ≠ 0) :
    0 < (∑ i, w i) ∧ ∀ t : K,
      t • w ∈ Set.range (fun s : StdSimplex K ι => ⇑s.weights) ↔ t = (∑ i, w i)⁻¹ := by
  have hpos := (Fintype.sum_pos_iff_of_nonneg hw).2 (lt_of_le_of_ne hw hne.symm)
  refine ⟨hpos, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hsum := (StdSimplex.mem_range_toFun_comp_weights_iff.mp ht).2
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
    rw [← one_div, eq_div_iff hpos.ne']
    exact hsum
  · subst t
    refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i => ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hw i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

end EpsilonEridani
