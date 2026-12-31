/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Instances.Matrix

/-!
# Jacobian determinants of maps between finite tuples

A coordinate that is constant on a set forces the Jacobian determinant
to vanish wherever the set is uniquely differentiable and the map is differentiable. The
inclusion of real tuples into complex tuples has Jacobian determinant one. Pointwise
`C¹` regularity on a set implies continuity of the Jacobian determinant there.
-/

public section

open Set

namespace EpsilonEridani

/-- If one coordinate is constant on `s`, the Jacobian determinant of a map
vanishes at each point of `s` where the map is differentiable and `s` is uniquely
differentiable. Each row records the derivative in one standard basis direction. -/
theorem det_fderiv_eq_zero_of_eqOn_const {𝕜 𝕜' ι : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜 𝕜']
    [Fintype ι] [DecidableEq ι] {F : (ι → 𝕜) → ι → 𝕜'}
    {s : Set (ι → 𝕜)} {x : ι → 𝕜} {k : ι} {c : 𝕜'}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s) (hF : DifferentiableAt 𝕜 F x)
    (hc : EqOn (fun y ↦ F y k) (fun _ ↦ c) s) :
    (Matrix.of fun j ↦ fderiv 𝕜 F x (Pi.single j 1)).det = 0 := by
  have hd : fderiv 𝕜 (fun y ↦ F y k) x = 0 := by
    rw [← fderivWithin_eq_fderiv hs ((differentiableAt_pi.mp hF) k),
      fderivWithin_congr' hc hx]
    exact fderivWithin_const_apply c
  apply Matrix.det_eq_zero_of_column_eq_zero k
  intro j
  rw [Matrix.of_apply]
  have hj := congrArg (fun L : (ι → 𝕜) →L[𝕜] 𝕜' ↦ L (Pi.single j 1))
    ((fderiv_apply hF k).symm.trans hd)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_apply] using hj

/-- The complex Jacobian determinant of the coordinatewise inclusion of real tuples
is one. -/
theorem det_fderiv_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (Matrix.of fun j ↦ fderiv ℝ (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) x
      (Pi.single j 1)).det = 1 := by
  have hd : HasFDerivAt (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ))
      (ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)) x :=
    hasFDerivAt_pi.mpr fun i ↦ Complex.ofRealCLM.hasFDerivAt.comp x
      (hasFDerivAt_apply (𝕜 := ℝ) i x)
  rw [hd.fderiv]
  have hm : (Matrix.of fun j ↦ (ContinuousLinearMap.pi
      (fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))) (Pi.single j 1)) =
      (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Pi.single_apply, hij, Ne.symm hij]
  rw [hm, Matrix.det_one]

/-- The Jacobian determinant is continuous on a set where the map is `C¹` at each point. -/
theorem continuousOn_det_fderiv {𝕜 𝕜' ι : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜 𝕜']
    [Fintype ι] [DecidableEq ι] {F : (ι → 𝕜) → ι → 𝕜'} {s : Set (ι → 𝕜)}
    (hF : ∀ x ∈ s, ContDiffAt 𝕜 1 F x) :
    ContinuousOn (fun x ↦ (Matrix.of fun j ↦ fderiv 𝕜 F x (Pi.single j 1)).det) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_).matrix_det
  exact (continuous_apply j).continuousAt.comp
    ((((hF x x.prop).continuousAt_fderiv (by simp)).comp
      continuous_subtypeVal.continuousAt).clm_apply continuousAt_const)

end EpsilonEridani
