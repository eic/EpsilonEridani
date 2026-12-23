/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Generator
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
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
agrees with evolution by the corresponding principal block.
-/

public section

noncomputable section

open scoped Matrix
open NormedSpace TauCeti.Semigroups

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {ι : Type*} [Fintype ι]

/-- Evolution of coefficients on a finite index type, for the fixed
anomalous-dimension matrix `γ`. Time is measured in logarithmic scale differences. -/
def renormalizationGroup (γ : Matrix ι ι ℝ) :
    StronglyContinuousGroup (ι → ℝ) :=
  StronglyContinuousGroup.ofBounded γ.mulVecLin.toContinuousLinearMap

/-- The bounded-generator description of the coefficient group. -/
theorem renormalizationGroup_def (γ : Matrix ι ι ℝ) :
    renormalizationGroup γ =
      StronglyContinuousGroup.ofBounded γ.mulVecLin.toContinuousLinearMap := (rfl)

/-- The infinitesimal generator acts by multiplication by the anomalous-dimension matrix. -/
@[simp]
theorem renormalizationGroup_generator (γ : Matrix ι ι ℝ) :
    (renormalizationGroup γ).generator = γ.mulVecLin.toPMap ⊤ := by
  rw [renormalizationGroup_def, StronglyContinuousGroup.ofBounded_generator,
    LinearMap.coe_toContinuousLinearMap]

/-- The generator is defined on the entire finite-dimensional coefficient space. -/
@[simp]
theorem renormalizationGroup_domain_eq_top (γ : Matrix ι ι ℝ) :
    (renormalizationGroup γ).domain = ⊤ := by
  rw [renormalizationGroup_def, StronglyContinuousGroup.ofBounded_domain_eq_top]

/-- The matrix and operator exponentials agree in the coordinate basis, by TauCeti's
`ContinuousLinearMap.toMatrix_exp`. -/
private theorem exp_smul_mulVecLin_toContinuousLinearMap [DecidableEq ι]
    (γ : Matrix ι ι ℝ) (t : ℝ) :
    exp (t • γ.mulVecLin.toContinuousLinearMap) =
      (exp (t • γ)).mulVecLin.toContinuousLinearMap := by
  have h := ContinuousLinearMap.toMatrix_exp (Pi.basisFun ℝ ι)
    (t • γ.mulVecLin.toContinuousLinearMap)
  simp only [LinearMap.toMatrix_eq_toMatrix', ContinuousLinearMap.toLinearMap_smul, map_smul,
    LinearMap.coe_toContinuousLinearMap, Matrix.toMatrix'_mulVecLin] at h
  apply ContinuousLinearMap.coe_injective
  rw [LinearMap.coe_toContinuousLinearMap, ← h, LinearMap.mulVecLin_toMatrix']

/-- The evolution at a logarithmic scale separation `t` acts by the matrix exponential
`exp (t • γ)`. -/
theorem renormalizationGroup_apply [DecidableEq ι] (γ : Matrix ι ι ℝ)
    (t : ℝ) (c : ι → ℝ) :
    renormalizationGroup γ t c = exp (t • γ) *ᵥ c := by
  simp only [renormalizationGroup_def, StronglyContinuousGroup.ofBounded_apply,
    exp_smul_mulVecLin_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]

/-- The coefficient orbit solves `dc / d(log μ) = γ c` at every real time. -/
theorem hasDerivAt_renormalizationGroup (γ : Matrix ι ι ℝ)
    (t : ℝ) (c : ι → ℝ) :
    HasDerivAt (fun s : ℝ => renormalizationGroup γ s c)
      (γ *ᵥ renormalizationGroup γ t c) t := by
  rw [renormalizationGroup_def]
  simp only [StronglyContinuousGroup.ofBounded_apply]
  have h := γ.mulVecLin.toContinuousLinearMap.hasDerivAt_exp_smul_apply t c
  rw [← ContinuousLinearMap.apply_exp_smul_apply] at h
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using h

/-- Every solution of the autonomous coefficient equation is determined by its value at any
one logarithmic scale, both forwards and backwards in scale. -/
theorem eq_renormalizationGroup_of_hasDerivAt
    (γ : Matrix ι ι ℝ) {c : ℝ → ι → ℝ}
    (hc : ∀ t, HasDerivAt c (γ *ᵥ c t) t) (s t : ℝ) :
    c t = renormalizationGroup γ (t - s) (c s) := by
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun u => (hc u).continuousAt
  have hzero (u : ℝ) : c u = renormalizationGroup γ u (c 0) := by
    rw [renormalizationGroup_def, StronglyContinuousGroup.ofBounded_apply]
    rcases le_total 0 u with hu | hu
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
        hcont.continuousOn (fun v _ => by
          simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
            using (hc v).hasDerivWithinAt) hu
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic
        hcont.continuousOn (fun v _ => by
          simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
            using (hc v).hasDerivWithinAt) hu
  rw [hzero s, ← StronglyContinuousGroup.map_add_apply, sub_add_cancel, ← hzero t]

/-- In a diagonal anomalous-dimension matrix, each coefficient has independent scalar running. -/
@[simp]
theorem renormalizationGroup_diagonal_apply [DecidableEq ι] (d : ι → ℝ) (t : ℝ)
    (c : ι → ℝ) (o : ι) :
    renormalizationGroup (Matrix.diagonal d) t c o = Real.exp (t * d o) * c o := by
  rw [renormalizationGroup_apply, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [Matrix.mulVec_diagonal, Real.exp_eq_exp_ℝ]

/-- Restricting the evolution to a subset of indices that receives no contributions from omitted
coefficients agrees with evolution by the corresponding principal block. -/
theorem renormalizationGroup_apply_comp_of_injective {κ : Type*} [Fintype κ]
    (γ : Matrix ι ι ℝ) (e : κ → ι) (he : Function.Injective e)
    (hγ : ∀ i j, j ∉ Set.range e → γ (e i) j = 0) (t : ℝ) (c : ι → ℝ) :
    (renormalizationGroup γ t c) ∘ e =
      renormalizationGroup (γ.submatrix e e) t (c ∘ e) := by
  let R : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  have h : R.comp γ.mulVecLin.toContinuousLinearMap =
      (γ.submatrix e e).mulVecLin.toContinuousLinearMap.comp R := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    simp only [ContinuousLinearMap.comp_apply, R, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    symm
    exact Fintype.sum_of_injective e he _ _ (fun j hj => by rw [hγ i j hj, zero_mul])
      fun _ => rfl
  have ht : R.comp (t • γ.mulVecLin.toContinuousLinearMap) =
      (t • (γ.submatrix e e).mulVecLin.toContinuousLinearMap).comp R := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h]
  rw [renormalizationGroup_def, renormalizationGroup_def,
    StronglyContinuousGroup.ofBounded_apply, StronglyContinuousGroup.ofBounded_apply]
  exact congrArg (fun f : (ι → ℝ) →L[ℝ] (κ → ℝ) => f c) (R.comp_exp_of_comp_eq ht)

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
