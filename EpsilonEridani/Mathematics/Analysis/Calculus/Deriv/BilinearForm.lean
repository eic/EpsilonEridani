/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-!
# Derivatives of a bilinear map along lines

A bilinear map `B : M →ₗ[𝕜] N →ₗ[𝕜] F` over a normed field `𝕜`, with values in a normed space `F`,
evaluated on two points moving along lines, `s ↦ B (a + s • b) (c + s • d)`, is a polynomial of
degree two in `s`. It is therefore differentiable, with the derivative given by the product rule,
`B (a + t • b) d + B b (c + t • d)` at `t`.

No topology on `M` or `N` is needed, nor any symmetry of `B`; a bilinear form
`LinearMap.BilinForm 𝕜 M` is the case `N = M` and `F = 𝕜`. This is the form in which first-order
variations of the scalar products of momenta are computed when the momenta are moved along a line
in a momentum space carrying only an algebraic bilinear form.

## Main statements

* `LinearMap.hasDerivAt_apply_add_smul_add_smul`: the product rule for
  `s ↦ B (a + s • b) (c + s • d)`.
-/

public section

namespace LinearMap

variable {𝕜 M N F : Type*} [NontriviallyNormedField 𝕜] [AddCommMonoid M] [Module 𝕜 M]
  [AddCommMonoid N] [Module 𝕜 N] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The product rule for a bilinear map along two lines: `s ↦ B (a + s • b) (c + s • d)` has
derivative `B (a + t • b) d + B b (c + t • d)` at `t`. -/
theorem hasDerivAt_apply_add_smul_add_smul (B : M →ₗ[𝕜] N →ₗ[𝕜] F) (a b : M) (c d : N) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 => B (a + s • b) (c + s • d))
      (B (a + t • b) d + B b (c + t • d)) t := by
  have hfun : (fun s : 𝕜 => B (a + s • b) (c + s • d)) =
      fun s => B a c + s • (B a d + B b c) + s ^ 2 • B b d := by
    funext s
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [hfun]
  refine ((((hasDerivAt_id' t).smul_const (B a d + B b c)).const_add (B a c)).add
    ((hasDerivAt_pow 2 t).smul_const (B b d))).congr_deriv ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

end LinearMap
