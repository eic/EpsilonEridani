/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Real contours in complex coordinate space

A smoothly varying imaginary displacement of real coordinates defines a smooth map into
complex coordinate space. This applies to homotopies whose displacement time varies with
the input as well as to a displacement at fixed time.

Restricting a jointly analytic function to real coordinates gives a smooth real part at
each fixed parameter. Its derivative is the real part of the complex derivative applied
to a real coordinate direction.
-/

public section

namespace EpsilonEridani

/-- An imaginary displacement of real coordinates is as smooth as the original
coordinates, displacement direction and scalar time. -/
theorem contDiffAt_imaginary_displacement {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
    {p w : X → ι → ℝ} {y : X}
    (τ : X → ℝ) (hp : ContDiffAt ℝ k p y) (hw : ContDiffAt ℝ k w y) (hτ : ContDiffAt ℝ k τ y) :
    ContDiffAt ℝ k (fun z i ↦ (p z i : ℂ) + (τ z : ℂ) * (Complex.I * (w z i : ℂ))) y := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hcast : ContDiff ℝ k (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hcast.contDiffAt.comp y (contDiffAt_pi.mp hp i)).add ((hcast.contDiffAt.comp y hτ).mul
    (contDiffAt_const.mul (hcast.contDiffAt.comp y (contDiffAt_pi.mp hw i))))

section RealContour

variable {κ : Type*}

/-- The coordinatewise inclusion of real coordinates into complex coordinates. -/
noncomputable def realContourCLM : (κ → ℝ) →L[ℝ] (κ → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM

@[simp]
theorem realContourCLM_apply (y : κ → ℝ) :
    realContourCLM y = fun i ↦ (y i : ℂ) := by
  ext i
  simp [realContourCLM]

open Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {f : V × (κ → ℂ) → ℂ} {z : V} {x : κ → ℝ}

/-- At fixed parameter, the real part of a jointly analytic function is smooth along
the real contour. -/
theorem contDiffAt_re_realContour [Fintype κ] {k : WithTop ℕ∞}
    (hf : AnalyticAt ℂ f (z, fun i ↦ (x i : ℂ))) :
    ContDiffAt ℝ k (fun y : κ → ℝ ↦ (f (z, fun i ↦ (y i : ℂ))).re) x := by
  rw [← realContourCLM_apply x] at hf
  have ha : ContDiffAt ℝ k f (z, realContourCLM x) :=
    hf.contDiffAt.restrict_scalars ℝ
  simpa only [Function.comp_def, realContourCLM_apply, reCLM_apply] using
    reCLM.contDiff.contDiffAt.comp x
      (ha.comp x (contDiffAt_const.prodMk realContourCLM.contDiff.contDiffAt))

/-- The real derivative along the real contour applies the complex derivative to the
direction with fixed parameter and then takes its real part. -/
theorem fderiv_re_realContour_apply [Finite κ]
    (hf : DifferentiableAt ℂ f (z, fun i ↦ (x i : ℂ))) (v : κ → ℝ) :
    fderiv ℝ (fun y : κ → ℝ ↦ (f (z, fun i ↦ (y i : ℂ))).re) x v =
      (fderiv ℂ f (z, fun i ↦ (x i : ℂ)) (0, fun i ↦ (v i : ℂ))).re := by
  let := Fintype.ofFinite κ
  rw [← realContourCLM_apply x] at hf
  have hpair := (hasFDerivAt_const (𝕜 := ℝ) (c := z) (x := x)).prodMk
    realContourCLM.hasFDerivAt
  have h := reCLM.comp_hasFDerivAt ((hf.hasFDerivAt.restrictScalars ℝ).comp x hpair)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_restrictScalars', zero_apply,
    realContourCLM_apply, reCLM_apply] using DFunLike.congr_fun h.fderiv v

end RealContour

end EpsilonEridani
