/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of a bilinear form along lines

A bilinear form `B` on a vector space `M` over a normed field `𝕜` evaluated on two points moving
along lines, `s ↦ B (a + s • b) (c + s • d)`, is a polynomial of degree two in `s`. It is therefore
differentiable, with the derivative given by the product rule,
`B (a + t • b) d + B b (c + t • d)` at `t`.

No topology on `M` is needed, nor any symmetry of `B`. This is the form in which first-order
variations of the scalar products of momenta are computed when the momenta are moved along a line
in a momentum space carrying only an algebraic bilinear form.

## Main statements

* `LinearMap.BilinForm.hasDerivAt_apply_add_smul_add_smul`: the product rule for
  `s ↦ B (a + s • b) (c + s • d)`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- The product rule for a bilinear form along two lines: `s ↦ B (a + s • b) (c + s • d)` has
derivative `B (a + t • b) d + B b (c + t • d)` at `t`. -/
theorem hasDerivAt_apply_add_smul_add_smul (B : BilinForm 𝕜 M) (a b c d : M) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 => B (a + s • b) (c + s • d))
      (B (a + t • b) d + B b (c + t • d)) t := by
  have hfun : (fun s : 𝕜 => B (a + s • b) (c + s • d)) =
      fun s => B a c + (B a d + B b c) * s + s ^ 2 * B b d := by
    funext s
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  refine ((((hasDerivAt_id' t).const_mul (B a d + B b c)).const_add (B a c)).add
    ((hasDerivAt_pow 2 t).mul_const (B b d))).congr_deriv ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

end LinearMap.BilinForm
