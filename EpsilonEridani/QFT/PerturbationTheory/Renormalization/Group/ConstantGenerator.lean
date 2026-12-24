/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Generator
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Renormalisation-group evolution with a constant generator

For a fixed anomalous-dimension matrix `γ`, the autonomous coefficient equation is
`dc / d(log μ) = γ c`. Its time variable is the difference of logarithms of two positive
renormalisation scales. The resulting group is TauCeti's `StronglyContinuousGroup.ofBounded`.
The generator is assumed constant in log μ, as for evolution at frozen coupling. Running-coupling
evolution requires a scale-dependent generator.

The action at time `t` on coefficients `c` is `exp (t • γ) *ᵥ c`. It solves the coefficient
equation uniquely given the coefficients at any one scale. For a diagonal matrix the coefficients
run independently. Restriction to a block receiving no contributions from omitted coefficients
agrees with evolution by the corresponding principal block, using
`Matrix.exp_mulVec_comp_of_injective`.

## References

The coefficient equation uses `ContinuousLinearMap.hasDerivAt_exp_smul_apply` and
its uniqueness uses `ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt` and
`ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic` from
`TauCeti.Analysis.Normed.Operator.Exponential`.
-/

public section

noncomputable section

open scoped Matrix
open NormedSpace TauCeti.Semigroups

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {ι : Type*} [Fintype ι]

/-- Evolution of coefficients on a finite index type, for the fixed
anomalous-dimension matrix `γ`. Time is measured in logarithmic scale differences. -/
def constantRenormalizationGroup (γ : Matrix ι ι ℝ) :
    StronglyContinuousGroup (ι → ℝ) :=
  StronglyContinuousGroup.ofBounded γ.mulVecLin.toContinuousLinearMap

/-- The bounded-generator description of the coefficient group. -/
theorem constantRenormalizationGroup_def (γ : Matrix ι ι ℝ) :
    constantRenormalizationGroup γ =
      StronglyContinuousGroup.ofBounded γ.mulVecLin.toContinuousLinearMap := (rfl)

/-- The infinitesimal generator acts by multiplication by the anomalous-dimension matrix. -/
@[simp]
theorem constantRenormalizationGroup_generator (γ : Matrix ι ι ℝ) :
    (constantRenormalizationGroup γ).generator = γ.mulVecLin.toPMap ⊤ := by
  rw [constantRenormalizationGroup_def, StronglyContinuousGroup.ofBounded_generator,
    LinearMap.coe_toContinuousLinearMap]

/-- The generator is defined on the entire finite-dimensional coefficient space. -/
@[simp]
theorem constantRenormalizationGroup_domain_eq_top (γ : Matrix ι ι ℝ) :
    (constantRenormalizationGroup γ).domain = ⊤ := by
  rw [constantRenormalizationGroup_def, StronglyContinuousGroup.ofBounded_domain_eq_top]

/-- The evolution at a logarithmic scale separation `t` acts by the matrix exponential
`exp (t • γ)`. -/
theorem constantRenormalizationGroup_apply [DecidableEq ι] (γ : Matrix ι ι ℝ)
    (t : ℝ) (c : ι → ℝ) :
    constantRenormalizationGroup γ t c = exp (t • γ) *ᵥ c := by
  rw [constantRenormalizationGroup_def, StronglyContinuousGroup.ofBounded_apply,
    ← Matrix.mulVecLin_toContinuousLinearMap_apply, ← Matrix.exp_mulVecLin_toContinuousLinearMap]
  simp only [map_smul]

/-- The coefficient orbit solves `dc / d(log μ) = γ c` at every real time. -/
theorem hasDerivAt_constantRenormalizationGroup (γ : Matrix ι ι ℝ)
    (t : ℝ) (c : ι → ℝ) :
    HasDerivAt (fun s : ℝ => constantRenormalizationGroup γ s c)
      (γ *ᵥ constantRenormalizationGroup γ t c) t := by
  rw [constantRenormalizationGroup_def]
  simp only [StronglyContinuousGroup.ofBounded_apply]
  have h := γ.mulVecLin.toContinuousLinearMap.hasDerivAt_exp_smul_apply t c
  rw [← ContinuousLinearMap.apply_exp_smul_apply] at h
  simpa only [Matrix.mulVecLin_toContinuousLinearMap_apply] using h

/-- Every solution of the autonomous coefficient equation is determined by its value at any
one logarithmic scale, both forwards and backwards in scale. -/
theorem eq_constantRenormalizationGroup_of_hasDerivAt
    (γ : Matrix ι ι ℝ) {c : ℝ → ι → ℝ}
    (hc : ∀ t, HasDerivAt c (γ *ᵥ c t) t) (s t : ℝ) :
    c t = constantRenormalizationGroup γ (t - s) (c s) := by
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun u => (hc u).continuousAt
  have hc' (v : ℝ) : HasDerivAt c (γ.mulVecLin.toContinuousLinearMap (c v)) v := by
    simpa only [Matrix.mulVecLin_toContinuousLinearMap_apply] using hc v
  have hzero (u : ℝ) : c u = constantRenormalizationGroup γ u (c 0) := by
    rw [constantRenormalizationGroup_def, StronglyContinuousGroup.ofBounded_apply]
    rcases le_total 0 u with hu | hu
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
        hcont.continuousOn (fun v _ => (hc' v).hasDerivWithinAt) hu
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic
        hcont.continuousOn (fun v _ => (hc' v).hasDerivWithinAt) hu
  rw [hzero s, ← StronglyContinuousGroup.map_add_apply, sub_add_cancel, ← hzero t]

/-- In a diagonal anomalous-dimension matrix, each coefficient has independent scalar running. -/
@[simp]
theorem constantRenormalizationGroup_diagonal_apply [DecidableEq ι] (d : ι → ℝ) (t : ℝ)
    (c : ι → ℝ) (o : ι) :
    constantRenormalizationGroup (Matrix.diagonal d) t c o = Real.exp (t * d o) * c o := by
  rw [constantRenormalizationGroup_apply, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [Matrix.mulVec_diagonal, Real.exp_eq_exp_ℝ]

/-- Restricting the evolution to a subset of indices that receives no contributions from omitted
coefficients agrees with evolution by the corresponding principal block. -/
theorem constantRenormalizationGroup_apply_comp_of_injective {κ : Type*} [Fintype κ]
    (γ : Matrix ι ι ℝ) (e : κ → ι) (he : Function.Injective e)
    (hγ : ∀ i j, j ∉ Set.range e → γ (e i) j = 0) (t : ℝ) (c : ι → ℝ) :
    (constantRenormalizationGroup γ t c) ∘ e =
      constantRenormalizationGroup (γ.submatrix e e) t (c ∘ e) := by
  classical
  simpa only [constantRenormalizationGroup_apply, Matrix.submatrix_smul, Pi.smul_apply] using
    Matrix.exp_mulVec_comp_of_injective (t • γ) e he (fun i j hj => by simp [hγ i j hj]) c

/-- For a block lower triangular generator, restriction to a sublevel set of the grading
commutes with coefficient evolution by the corresponding principal block. -/
theorem constantRenormalizationGroup_apply_comp_of_blockTriangular
    {κ α : Type*} [Fintype κ] [LinearOrder α] (γ : Matrix ι ι ℝ) (b : ι → α)
    (hγ : γ.BlockTriangular (OrderDual.toDual ∘ b)) {k : α}
    (e : κ → ι) (he : Function.Injective e) (hrange : Set.range e = {i | b i ≤ k})
    (t : ℝ) (c : ι → ℝ) :
    (constantRenormalizationGroup γ t c) ∘ e =
      constantRenormalizationGroup (γ.submatrix e e) t (c ∘ e) := by
  apply constantRenormalizationGroup_apply_comp_of_injective γ e he
  intro i j hj
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  rw [hrange] at hi hj
  exact hγ (OrderDual.toDual_lt_toDual.2 (lt_of_le_of_lt hi (lt_of_not_ge hj)))

/-- For a block lower triangular generator, coefficients vanishing through a grading bound
remain zero at every scale. -/
theorem constantRenormalizationGroup_apply_eq_zero_of_blockTriangular
    {α : Type*} [LinearOrder α] (γ : Matrix ι ι ℝ) (b : ι → α)
    (hγ : γ.BlockTriangular (OrderDual.toDual ∘ b)) {k : α} (c : ι → ℝ)
    (hc : ∀ j, b j ≤ k → c j = 0) (t : ℝ) (o : ι) (ho : b o ≤ k) :
    constantRenormalizationGroup γ t c o = 0 := by
  classical
  rw [constantRenormalizationGroup_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : b j ≤ k
  · rw [hc j hj, mul_zero]
  · rw [(hγ.smul t).exp (OrderDual.toDual_lt_toDual.2 (ho.trans_lt (lt_of_not_ge hj))),
      zero_mul]

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
