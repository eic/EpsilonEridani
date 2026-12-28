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

The real part along real coordinates is as differentiable as the original complex function.
Its derivative is the real part of the complex derivative applied to a real coordinate
direction.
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

open Complex

variable {κ : Type*} {g : (κ → ℂ) → ℂ} {x : κ → ℝ}

attribute [local instance] Fintype.ofFinite in
/-- The real part of a complex `C^k` function is `C^k` along the real contour. -/
theorem contDiffAt_re_realContour [Finite κ] {k : WithTop ℕ∞}
    (hg : ContDiffAt ℂ k g (fun i ↦ (x i : ℂ))) :
    ContDiffAt ℝ k (fun y : κ → ℝ ↦ (g fun i ↦ (y i : ℂ)).re) x := by
  let L : (κ → ℝ) →L[ℝ] (κ → ℂ) := ContinuousLinearMap.piMap fun _ ↦ ofRealCLM
  have hL (y : κ → ℝ) : L y = fun i ↦ (y i : ℂ) := by
    ext i
    simp only [L, ContinuousLinearMap.coe_piMap', Pi.map_apply, ofRealCLM_apply]
  rw [← hL x] at hg
  have ha : ContDiffAt ℝ k g (L x) := hg.restrict_scalars ℝ
  simpa only [Function.comp_def, hL, reCLM_apply] using
    reCLM.contDiff.contDiffAt.comp x (ha.comp x L.contDiff.contDiffAt)

/-- The real derivative along the real contour applies the complex derivative to the
complexified real direction and then takes its real part. -/
theorem fderiv_re_realContour_apply [Finite κ]
    (hg : DifferentiableAt ℂ g (fun i ↦ (x i : ℂ))) (v : κ → ℝ) :
    fderiv ℝ (fun y : κ → ℝ ↦ (g fun i ↦ (y i : ℂ)).re) x v =
      (fderiv ℂ g (fun i ↦ (x i : ℂ)) (fun i ↦ (v i : ℂ))).re := by
  let := Fintype.ofFinite κ
  let L : (κ → ℝ) →L[ℝ] (κ → ℂ) := ContinuousLinearMap.piMap fun _ ↦ ofRealCLM
  have hL (y : κ → ℝ) : L y = fun i ↦ (y i : ℂ) := by
    ext i
    simp only [L, ContinuousLinearMap.coe_piMap', Pi.map_apply, ofRealCLM_apply]
  rw [← hL x] at hg
  have h := reCLM.comp_hasFDerivAt ((hg.hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', hL, reCLM_apply] using DFunLike.congr_fun h.fderiv v

end RealContour

end EpsilonEridani
