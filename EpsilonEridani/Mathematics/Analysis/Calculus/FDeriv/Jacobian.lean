/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Complex Jacobian determinants of maps on real tuples

A constant complex coordinate on a real box forces the corresponding Jacobian determinant
to vanish, including at the boundary when the box has nonempty interior. The inclusion
of real tuples into complex tuples has Jacobian determinant one.
-/

public section

open Set

namespace EpsilonEridani

variable {n : ℕ}

/-- The complex Jacobian determinant of a differentiable map on a real box vanishes
at every point of the box where the map is differentiable if one coordinate is constant
on the box. Each row of the matrix records the derivative in one standard basis direction. -/
theorem det_fderiv_eq_zero_of_eqOn_const {F : (Fin n → ℝ) → Fin n → ℂ}
    {a b x : Fin n → ℝ} {k : Fin n} {c : ℂ}
    (hab : ∀ j, a j < b j) (hx : x ∈ Icc a b) (hF : DifferentiableAt ℝ F x)
    (hc : EqOn (fun y ↦ F y k) (fun _ ↦ c) (Icc a b)) :
    (Matrix.of fun j ↦ fderiv ℝ F x (Pi.single j 1)).det = 0 := by
  have hu : UniqueDiffWithinAt ℝ (Icc a b) x := by
    refine uniqueDiffOn_convex (convex_Icc a b) ?_ x hx
    rw [← Set.pi_univ_Icc, interior_pi_set finite_univ]
    simp only [interior_Icc, Set.pi_nonempty_iff, mem_univ, true_implies]
    exact fun i ↦ nonempty_Ioo.mpr (hab i)
  have hd : fderiv ℝ (fun y ↦ F y k) x = 0 := by
    rw [← fderivWithin_eq_fderiv hu ((differentiableAt_pi.mp hF) k),
      fderivWithin_congr' hc hx]
    exact fderivWithin_const_apply c
  apply Matrix.det_eq_zero_of_column_eq_zero k
  intro j
  rw [Matrix.of_apply]
  have hj := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℂ ↦ L (Pi.single j 1))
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

end EpsilonEridani
