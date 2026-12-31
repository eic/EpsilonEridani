/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.Mul

/-!
# Functionals which diagonalise the exponential of a bounded operator

A bounded linear map `φ` into a Banach algebra which turns an operator `A` into multiplication by
`κ` turns `exp A` into multiplication by `exp κ`. An integral transform that diagonalises an
operator in this way therefore diagonalises the linear evolution which the operator generates.

## Main results

* `ContinuousLinearMap.apply_exp_apply_of_apply_eq_mul`: if `φ (A x) = κ * φ x` for every `x`, then
  `φ (exp A x) = exp κ * φ x`.
-/

public section

open NormedSpace

namespace ContinuousLinearMap

variable {𝕜 X R : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]

/-- If a bounded linear map `φ` into a Banach algebra intertwines the operator `A` with left
multiplication by `κ`, then it intertwines `exp A` with left multiplication by `exp κ`. -/
theorem apply_exp_apply_of_apply_eq_mul (φ : X →L[𝕜] R) {A : X →L[𝕜] X} {κ : R}
    (h : ∀ x, φ (A x) = κ * φ x) (x : X) : φ (exp A x) = exp κ * φ x := by
  have h' := DFunLike.congr_fun
    (comp_exp_of_comp_eq φ (B := ContinuousLinearMap.mul 𝕜 R κ) (ext h)) x
  simpa only [comp_apply, TauCeti.exp_mulLeft_apply] using h'

end ContinuousLinearMap
