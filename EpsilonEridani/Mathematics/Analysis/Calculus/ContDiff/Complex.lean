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
import Physlib.Mathematics.ForMathlib.FDerivCurry

/-!
# Smooth maps on real and complex coordinates

A smoothly varying imaginary displacement of real coordinates defines a smooth map into
complex coordinate space. This applies to homotopies whose displacement time varies with
the input as well as to a displacement at fixed time.

Restricting a function to real coordinates and taking its real part preserves real smoothness.
For a complex differentiable function, the real derivative of this restriction is obtained by
applying the complex derivative to the complexified direction and taking its real part.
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

section RealCoordinates

open Complex

variable {κ : Type*} {x : κ → ℝ}

private noncomputable def ofRealPiCLM : (κ → ℝ) →L[ℝ] (κ → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ ofRealCLM

private theorem ofRealPiCLM_apply (y : κ → ℝ) :
    ofRealPiCLM y = fun i ↦ (y i : ℂ) := by
  ext i
  simp only [ofRealPiCLM, ContinuousLinearMap.coe_piMap', Pi.map_apply, ofRealCLM_apply]

/-- The real part of a real `C^k` function is `C^k` when restricted to real coordinates.
The `Fintype` instance supplies the Pi-space norms in the statement. -/
theorem contDiffAt_re_ofReal_pi [Fintype κ] {k : WithTop ℕ∞} {g : (κ → ℂ) → ℂ}
    (hg : ContDiffAt ℝ k g (fun i ↦ (x i : ℂ))) :
    ContDiffAt ℝ k (fun y : κ → ℝ ↦ (g fun i ↦ (y i : ℂ)).re) x := by
  rw [← ofRealPiCLM_apply x] at hg
  simpa only [Function.comp_def, ofRealPiCLM_apply, reCLM_apply] using
    reCLM.contDiff.contDiffAt.comp x (hg.comp x (ofRealPiCLM (κ := κ)).contDiff.contDiffAt)

/-- The real derivative of the real part along real coordinates applies the complex derivative
to the complexified real direction and then takes its real part. -/
theorem fderiv_re_ofReal_pi_apply [Finite κ] (g : (κ → ℂ) → ℂ)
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

/-- With the first coordinate held fixed, the derivative of the real part along real
coordinates uses the complex derivative in the second coordinate. -/
theorem fderiv_re_ofReal_pi_snd_apply [Finite κ] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V} (f : V × (κ → ℂ) → ℂ)
    (hf : DifferentiableAt ℂ f (z, fun i ↦ (x i : ℂ))) (v : κ → ℝ) :
    fderiv ℝ (fun y : κ → ℝ ↦ (f (z, fun i ↦ (y i : ℂ))).re) x v =
      (fderiv ℂ f (z, fun i ↦ (x i : ℂ)) (0, fun i ↦ (v i : ℂ))).re := by
  let := Fintype.ofFinite κ
  have hs : DifferentiableAt ℂ (Function.curry f z) (fun i ↦ (x i : ℂ)) :=
    hf.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℂ) z (fun i ↦ (x i : ℂ))).differentiableAt
  rw [← fderiv_curry_snd f z (fun i ↦ (x i : ℂ)) hf (fun i ↦ (v i : ℂ))]
  exact fderiv_re_ofReal_pi_apply (Function.curry f z) hs v

end RealCoordinates

end EpsilonEridani
