/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic

/-!
# Finite products of strongly continuous semigroups

The generator of the coordinatewise action acts coordinatewise, with domain the product of
the domains. If each semigroup is contractive, so is the product in the supremum norm.
-/

public section

open scoped NNReal
open TauCeti.Semigroups

namespace EpsilonEridani

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

/-- The strongly continuous semigroup acting separately on each coordinate of a finite product. -/
noncomputable def piStronglyContinuousSemigroup (S : ∀ i, StronglyContinuousSemigroup (X i)) :
    StronglyContinuousSemigroup (∀ i, X i) where
  toFun t := ContinuousLinearMap.pi fun i => (S i t).comp (ContinuousLinearMap.proj i)
  map_zero' := by
    ext x i
    exact (S i).map_zero_apply (x i)
  map_add' s t := by
    ext x i
    exact (S i).map_add_apply s t (x i)
  continuousAt_zero' x :=
    continuousAt_pi.2 fun i => (S i).continuousAt_zero (x i)

/-- The product semigroup acts on each coordinate by that coordinate's semigroup. -/
@[simp]
theorem piStronglyContinuousSemigroup_apply (S : ∀ i, StronglyContinuousSemigroup (X i)) (t : ℝ≥0)
    (x : ∀ i, X i) (i : ι) : piStronglyContinuousSemigroup S t x i = S i t (x i) :=
  (rfl)

/-- A pair belongs to the product generator graph exactly when each coordinate pair belongs
to its own generator graph. -/
theorem mem_graph_generator_piStronglyContinuousSemigroup_iff
    (S : ∀ i, StronglyContinuousSemigroup (X i)) {x y : ∀ i, X i} :
    (x, y) ∈ (piStronglyContinuousSemigroup S).generator.graph ↔
      ∀ i, (x i, y i) ∈ (S i).generator.graph := by
  simp only [StronglyContinuousSemigroup.mem_graph_generator_iff_tendsto, tendsto_pi_nhds]
  simp [StronglyContinuousSemigroup.realOperator_def]

/-- The coordinatewise action of contraction semigroups is contractive in the supremum norm. -/
noncomputable def piContractionSemigroup (S : ∀ i, ContractionSemigroup (X i)) :
    ContractionSemigroup (∀ i, X i) where
  toStronglyContinuousSemigroup :=
    piStronglyContinuousSemigroup fun i => (S i).toStronglyContinuousSemigroup
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    exact ((S i t).le_opNorm (x i)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((S i).contracting t)).trans (norm_le_pi_norm x i))

/-- The contraction product acts on each coordinate by that coordinate's semigroup. -/
@[simp]
theorem piContractionSemigroup_apply (S : ∀ i, ContractionSemigroup (X i)) (t : ℝ≥0)
    (x : ∀ i, X i) (i : ι) : piContractionSemigroup S t x i = S i t (x i) :=
  (rfl)

/-- The underlying strongly continuous semigroup is the coordinatewise product. -/
@[simp]
theorem piContractionSemigroup_toStronglyContinuousSemigroup
    (S : ∀ i, ContractionSemigroup (X i)) :
    (piContractionSemigroup S).toStronglyContinuousSemigroup =
      piStronglyContinuousSemigroup (fun i => (S i).toStronglyContinuousSemigroup) :=
  (rfl)

end EpsilonEridani
