/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Derivatives along complex lines

The imaginary part of a complex differentiable function along a line in direction `I • u`
has real derivative given by the real part of its complex Fréchet derivative applied to `u`.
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

end EpsilonEridani
