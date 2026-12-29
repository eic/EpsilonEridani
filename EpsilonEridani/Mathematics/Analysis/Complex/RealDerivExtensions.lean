/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Physlib.Mathematics.ForMathlib.FDerivCurry

/-!
# Real derivatives along complex lines and real coordinates

The imaginary part of a complex differentiable function along a line in direction `I • u`
has real derivative given by the real part of its complex Fréchet derivative applied to `u`.

Along real coordinates, the real Fréchet derivative of the real part is obtained by
applying the complex derivative to the complexified direction and taking its real part.
-/

public section

open Complex

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : E → ℂ}

/-- Along the line `w + t • (I • u)`, the derivative of the imaginary part of `D` is the
real part of the complex Fréchet derivative of `D` applied to `u`. -/
theorem hasDerivAt_im_comp_add_smul_I (w u : E) (t : ℝ)
    (h : DifferentiableAt ℂ D (w + t • (I • u))) :
    HasDerivAt (fun s : ℝ => (D (w + s • (I • u))).im)
      ((fderiv ℂ D (w + t • (I • u)) u).re) t := by
  have hline : HasDerivAt (fun s : ℝ => w + s • (I • u)) (I • u) t := by
    simpa using ((hasDerivAt_id t).smul_const (I • u)).const_add w
  have hc := (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
  simpa [Function.comp_def, map_smul, smul_eq_mul, I_mul_im] using
    (imCLM.hasFDerivAt.comp_hasDerivAt t hc)

section RealCoordinates

variable {κ : Type*} {x : κ → ℝ}

private noncomputable def ofRealPiCLM : (κ → ℝ) →L[ℝ] (κ → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ ofRealCLM

private theorem ofRealPiCLM_apply (y : κ → ℝ) :
    ofRealPiCLM y = fun i ↦ (y i : ℂ) := by
  ext i
  simp only [ofRealPiCLM, ContinuousLinearMap.coe_piMap', Pi.map_apply, ofRealCLM_apply]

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
