/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Generator
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Data.Matrix.Mul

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
agrees with evolution by the corresponding principal block, using TauCeti's
`Matrix.submatrix_mul_of_injective` and `ContinuousLinearMap.comp_exp_of_comp_eq`.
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
    ← Matrix.smul_mulVecLin_toContinuousLinearMap, Matrix.exp_mulVecLin_toContinuousLinearMap,
    Matrix.mulVecLin_toContinuousLinearMap_apply]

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
  rw [constantRenormalizationGroup_def, constantRenormalizationGroup_def,
    StronglyContinuousGroup.ofBounded_apply, StronglyContinuousGroup.ofBounded_apply]
  let restrict := (LinearMap.funLeft ℝ ℝ e).toContinuousLinearMap
  have hrestrict (v : ι → ℝ) : restrict v = v ∘ e := by
    ext i
    simp [restrict]
  have hintertwine : restrict.comp (t • γ.mulVecLin.toContinuousLinearMap) =
      (t • (γ.submatrix e e).mulVecLin.toContinuousLinearMap).comp restrict := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hrestrict,
      Matrix.mulVecLin_toContinuousLinearMap_apply, Function.comp_apply, Pi.smul_apply]
    -- Regard the input vector as a one-column matrix to restrict the matrix product.
    have h := Matrix.submatrix_mul_of_injective γ (Matrix.replicateCol Unit v) e e id he
      (fun i j hj => by_contra fun hn => hj (hγ i j hn))
    rw [← Matrix.replicateCol_mulVec] at h
    simpa only [Matrix.submatrix_apply, Matrix.replicateCol_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Function.comp_apply] using congrArg (t • ·) (congrFun₂ h i ())
  simpa only [ContinuousLinearMap.comp_apply, hrestrict] using
    congr($(ContinuousLinearMap.comp_exp_of_comp_eq restrict hintertwine) c)

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
