/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import TauCeti.Analysis.Semigroups.Group.Generator
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Renormalisation-group evolution of NRQCD coefficients

The operator truncation of a velocity power counting supplies a finite-dimensional real
coefficient space. For a fixed anomalous-dimension matrix `γ`, the autonomous renormalisation-group
equation is `dc / d(log μ) = γ c`. Its time variable is the difference of logarithms of two
positive renormalisation scales. The resulting group is the bounded-generator group of TauCeti,
`StronglyContinuousGroup.ofBounded`. The generator is held fixed, as appropriate for evolution
with a fixed anomalous-dimension matrix at a specified perturbative order.

The row of `γ` is the destination coefficient and the column is the source. Operator mixing
into operators of equal or lower total degree corresponds, in the dual coefficient equation, to
`γ` being block lower triangular with respect to total degree. The vanishing of entries with
destination degree below source degree is a hypothesis on the anomalous dimensions. The evolution
preserves this mixing pattern, so the coefficients of every smaller truncation evolve autonomously
by the corresponding principal block of `γ`.

## References

* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, Section III.
-/

public section

noncomputable section

open scoped Matrix
open NormedSpace TauCeti.Semigroups

namespace EpsilonEridani.QFT.Quarkonium.PowerCounting

variable {B : Type*} (P : PowerCounting B) {n : ℕ}

/-- Evolution of the coefficients retained through total degree `n`, for the fixed
anomalous-dimension matrix `γ`. Time is measured in logarithmic scale differences. -/
def renormalizationGroup (γ : Matrix (P.truncation n) (P.truncation n) ℝ) :
    StronglyContinuousGroup (P.truncation n → ℝ) :=
  StronglyContinuousGroup.ofBounded γ.mulVecLin.toContinuousLinearMap

/-- The bounded-generator description of the coefficient group. -/
theorem renormalizationGroup_def (γ : Matrix (P.truncation n) (P.truncation n) ℝ) :
    P.renormalizationGroup γ =
      StronglyContinuousGroup.ofBounded γ.mulVecLin.toContinuousLinearMap := (rfl)

open Classical in
/-- The evolution at a logarithmic scale separation `t` acts by the matrix exponential
`exp (t • γ)`. -/
theorem renormalizationGroup_apply (γ : Matrix (P.truncation n) (P.truncation n) ℝ)
    (t : ℝ) (c : P.truncation n → ℝ) :
    P.renormalizationGroup γ t c = exp (t • γ) *ᵥ c := by
  classical
  rw [renormalizationGroup_def, StronglyContinuousGroup.ofBounded_apply]
  have h := ContinuousLinearMap.toMatrix_exp (Pi.basisFun ℝ (P.truncation n))
    (t • γ.mulVecLin.toContinuousLinearMap)
  simp only [LinearMap.toMatrix_eq_toMatrix', ContinuousLinearMap.toLinearMap_smul, map_smul,
    LinearMap.coe_toContinuousLinearMap, Matrix.toMatrix'_mulVecLin] at h
  rw [← h, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  rfl

/-- The coefficient orbit solves `dc / d(log μ) = γ c` at every real time. -/
theorem hasDerivAt_renormalizationGroup (γ : Matrix (P.truncation n) (P.truncation n) ℝ)
    (t : ℝ) (c : P.truncation n → ℝ) :
    HasDerivAt (fun s : ℝ => P.renormalizationGroup γ s c)
      (γ *ᵥ P.renormalizationGroup γ t c) t := by
  rw [renormalizationGroup_def]
  simp only [StronglyContinuousGroup.ofBounded_apply]
  have h := γ.mulVecLin.toContinuousLinearMap.hasDerivAt_exp_smul_apply t c
  rw [← ContinuousLinearMap.apply_exp_smul_apply] at h
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using h

/-- Every solution of the autonomous coefficient equation is determined by its value at any
one logarithmic scale, both forwards and backwards in scale. -/
theorem eq_renormalizationGroup_of_hasDerivAt
    (γ : Matrix (P.truncation n) (P.truncation n) ℝ) {c : ℝ → P.truncation n → ℝ}
    (hc : ∀ t, HasDerivAt c (γ *ᵥ c t) t) (s t : ℝ) :
    c t = P.renormalizationGroup γ (t - s) (c s) := by
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun u => (hc u).continuousAt
  have hzero (u : ℝ) : c u = P.renormalizationGroup γ u (c 0) := by
    rw [renormalizationGroup_def, StronglyContinuousGroup.ofBounded_apply]
    rcases le_total 0 u with hu | hu
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
        hcont.continuousOn (fun v _ => (hc v).hasDerivWithinAt) hu
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic
        hcont.continuousOn (fun v _ => (hc v).hasDerivWithinAt) hu
  rw [hzero s, ← StronglyContinuousGroup.map_add_apply, sub_add_cancel, ← hzero t]

open Classical in
/-- In a diagonal anomalous-dimension matrix, each coefficient has independent scalar running. -/
@[simp]
theorem renormalizationGroup_diagonal_apply (d : P.truncation n → ℝ) (t : ℝ)
    (c : P.truncation n → ℝ) (o : P.truncation n) :
    P.renormalizationGroup (Matrix.diagonal d) t c o = Real.exp (t * d o) * c o := by
  classical
  rw [renormalizationGroup_apply, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [Matrix.mulVec_diagonal, Real.exp_eq_exp_ℝ]

/-- If the coefficients through total degree `k` vanish, they remain zero under arbitrary scale
changes when the anomalous-dimension matrix has triangular mixing. -/
theorem renormalizationGroup_apply_eq_zero_of_le
    (γ : Matrix (P.truncation n) (P.truncation n) ℝ)
    (hγ : γ.BlockTriangular (fun o => OrderDual.toDual (totalDegree (compositeDeg P.deg o))))
    {k : ℕ} (c : P.truncation n → ℝ)
    (hc : ∀ o : P.truncation n, totalDegree (compositeDeg P.deg o) ≤ k → c o = 0)
    (t : ℝ) (o : P.truncation n) (ho : totalDegree (compositeDeg P.deg o) ≤ k) :
    P.renormalizationGroup γ t c o = 0 := by
  classical
  rw [renormalizationGroup_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : totalDegree (compositeDeg P.deg j) ≤ k
  · rw [hc j hj, mul_zero]
  · have hij : totalDegree (compositeDeg P.deg o) < totalDegree (compositeDeg P.deg j) :=
      lt_of_le_of_lt ho (lt_of_not_ge hj)
    rw [(hγ.smul t).exp hij, zero_mul]

/-- Restricting the full coefficient evolution to a smaller truncation agrees with evolving the
restricted coefficients by the corresponding principal block, for arbitrary initial coefficients. -/
theorem renormalizationGroup_submatrix_truncation
    (γ : Matrix (P.truncation n) (P.truncation n) ℝ)
    (hγ : γ.BlockTriangular (fun o => OrderDual.toDual (totalDegree (compositeDeg P.deg o))))
    {k : ℕ} (hk : k ≤ n) (c : P.truncation n → ℝ)
    (t : ℝ) :
    let e : P.truncation k → P.truncation n := Set.inclusion (P.truncation_mono hk)
    (P.renormalizationGroup γ t c) ∘ e =
      P.renormalizationGroup (γ.submatrix e e) t (c ∘ e) := by
  classical
  dsimp only
  let e : P.truncation k → P.truncation n := Set.inclusion (P.truncation_mono hk)
  have he : Function.Injective e := Set.inclusion_injective _
  have hrange (j : P.truncation n) :
      j ∈ Set.range e ↔ totalDegree (compositeDeg P.deg j) ≤ k := by
    dsimp only [e]
    rw [Set.range_inclusion (P.truncation_mono hk)]
    exact P.mem_truncation
  -- The omitted coefficients do not contribute to the derivatives of the retained coefficients,
  -- so the restricted orbit solves the equation for the principal block.
  have hd (u : ℝ) : HasDerivAt (fun v => (P.renormalizationGroup γ v c) ∘ e)
      (γ.submatrix e e *ᵥ ((P.renormalizationGroup γ u c) ∘ e)) u := by
    refine hasDerivAt_pi.2 fun i => ?_
    have hsum : (γ.submatrix e e *ᵥ ((P.renormalizationGroup γ u c) ∘ e)) i =
        (γ *ᵥ P.renormalizationGroup γ u c) (e i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact Fintype.sum_of_injective e he _ _ (fun j hj => by
        have hi := (hrange (e i)).1 (Set.mem_range_self i)
        have hij : totalDegree (compositeDeg P.deg (e i)) <
            totalDegree (compositeDeg P.deg j) :=
          lt_of_le_of_lt hi (lt_of_not_ge (mt (hrange j).2 hj))
        rw [hγ hij, zero_mul]) fun _ => rfl
    rw [hsum]
    exact hasDerivAt_pi.1 (P.hasDerivAt_renormalizationGroup γ u c) (e i)
  have h := P.eq_renormalizationGroup_of_hasDerivAt (γ.submatrix e e) hd 0 t
  simpa only [sub_zero, StronglyContinuousGroup.map_zero_apply] using h

end EpsilonEridani.QFT.Quarkonium.PowerCounting
