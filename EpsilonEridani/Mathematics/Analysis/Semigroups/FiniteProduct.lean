/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic

/-!
# Finite products of contraction semigroups

The coordinatewise action of finitely many contraction semigroups is contractive in the
supremum norm. Its generator acts coordinatewise, with domain the product of the domains.
-/

public section

open scoped NNReal
open TauCeti.Semigroups

namespace EpsilonEridani

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

/-- The contraction semigroup acting separately on each coordinate of a finite product. -/
noncomputable def piContractionSemigroup (S : ∀ i, ContractionSemigroup (X i)) :
    ContractionSemigroup (∀ i, X i) where
  toFun t := ContinuousLinearMap.pi fun i => (S i t).comp (ContinuousLinearMap.proj i)
  map_zero' := by
    ext x i
    exact (S i).toStronglyContinuousSemigroup.map_zero_apply (x i)
  map_add' s t := by
    ext x i
    exact (S i).toStronglyContinuousSemigroup.map_add_apply s t (x i)
  continuousAt_zero' x :=
    continuousAt_pi.2 fun i => (S i).toStronglyContinuousSemigroup.continuousAt_zero (x i)
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    exact ((S i t).le_opNorm (x i)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((S i).contracting t)).trans (norm_le_pi_norm x i))

/-- The product semigroup acts on each coordinate by that coordinate's semigroup. -/
@[simp]
theorem piContractionSemigroup_apply (S : ∀ i, ContractionSemigroup (X i)) (t : ℝ≥0)
    (x : ∀ i, X i) (i : ι) : piContractionSemigroup S t x i = S i t (x i) :=
  (rfl)

/-- A pair belongs to the product generator graph exactly when each coordinate pair belongs
to its own generator graph. -/
@[simp]
theorem mem_graph_generator_piContractionSemigroup_iff (S : ∀ i, ContractionSemigroup (X i))
    {x y : ∀ i, X i} :
    (x, y) ∈ (piContractionSemigroup S).generator.graph ↔
      ∀ i, (x i, y i) ∈ (S i).generator.graph := by
  simp only [StronglyContinuousSemigroup.mem_graph_generator_iff_tendsto, tendsto_pi_nhds]
  simp [ContractionSemigroup.toStronglyContinuousSemigroup_realOperator_apply]

end EpsilonEridani
