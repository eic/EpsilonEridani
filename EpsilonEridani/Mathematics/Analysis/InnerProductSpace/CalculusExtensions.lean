/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic

/-!
# Differentiability of complex-valued radial functions

On a real inner product space the norm is differentiable away from the origin
(`DifferentiableAt.norm`). This file records the resulting differentiability of a radial function
`y ↦ (g ‖y‖ : ℂ)` cast to the complex numbers, the radial factor of a wave function on `ℝⁿ`.

## Main results

* `DifferentiableAt.ofReal_comp_norm`: if `g : ℝ → ℝ` is differentiable at `‖x‖` and `x ≠ 0`, then
  `y ↦ (g ‖y‖ : ℂ)` is differentiable at `x`.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away from the origin, the complex-valued radial function `y ↦ (g ‖y‖ : ℂ)` is differentiable
wherever `g` is differentiable at the norm. -/
protected theorem DifferentiableAt.ofReal_comp_norm {g : ℝ → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g ‖x‖) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : E ↦ (g ‖y‖ : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x
    (hg.comp x (DifferentiableAt.norm ℝ (f := id) differentiableAt_id hx))
