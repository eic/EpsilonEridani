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
# Real parts along real coordinates

Restricting a function to real coordinates and taking its real part preserves real smoothness.
For a complex differentiable function, the real derivative of this restriction is obtained by
applying the complex derivative to the complexified direction and taking its real part.
-/

public section

namespace EpsilonEridani

open Complex

variable {κ : Type*} {g : (κ → ℂ) → ℂ} {x : κ → ℝ}

private noncomputable def ofRealPiCLM : (κ → ℝ) →L[ℝ] (κ → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ ofRealCLM

private theorem ofRealPiCLM_apply (y : κ → ℝ) :
    ofRealPiCLM y = fun i ↦ (y i : ℂ) := by
  ext i
  simp only [ofRealPiCLM, ContinuousLinearMap.coe_piMap', Pi.map_apply, ofRealCLM_apply]

/-- The real part of a real `C^k` function is `C^k` when restricted to real coordinates. -/
theorem ContDiffAt.re_ofReal_pi [Fintype κ] {k : WithTop ℕ∞}
    (hg : ContDiffAt ℝ k g (fun i ↦ (x i : ℂ))) :
    ContDiffAt ℝ k (fun y : κ → ℝ ↦ (g fun i ↦ (y i : ℂ)).re) x := by
  rw [← ofRealPiCLM_apply x] at hg
  simpa only [Function.comp_def, ofRealPiCLM_apply, reCLM_apply] using
    reCLM.contDiff.contDiffAt.comp x (hg.comp x (ofRealPiCLM (κ := κ)).contDiff.contDiffAt)

/-- The real derivative of the real part along real coordinates applies the complex derivative
to the complexified real direction and then takes its real part. -/
theorem DifferentiableAt.fderiv_re_ofReal_pi_apply [Finite κ]
    (hg : DifferentiableAt ℂ g (fun i ↦ (x i : ℂ))) (v : κ → ℝ) :
    fderiv ℝ (fun y : κ → ℝ ↦ (g fun i ↦ (y i : ℂ)).re) x v =
      (fderiv ℂ g (fun i ↦ (x i : ℂ)) (fun i ↦ (v i : ℂ))).re := by
  let := Fintype.ofFinite κ
  rw [← ofRealPiCLM_apply x] at hg
  have h := reCLM.comp_hasFDerivAt
    ((hg.hasFDerivAt.restrictScalars ℝ).comp x (ofRealPiCLM (κ := κ)).hasFDerivAt)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ofRealPiCLM_apply, reCLM_apply] using
    DFunLike.congr_fun h.fderiv v

end EpsilonEridani
