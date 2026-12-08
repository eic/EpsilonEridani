/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric

/-!
# Entrywise calculus of matrices

Matrices carry no default norm, so derivatives of matrix-valued functions are taken entry by
entry. This file collects the entrywise rules used for tensors with two lower indices, which are
matrices `Matrix n n 𝕜`.

## Main statements

* `Matrix.transpose_eq_neg_of_hasDerivAt`, `Matrix.transpose_eq_neg_of_hasLineDerivAt`: the
  derivatives of an antisymmetric family of matrices are antisymmetric.
-/

public section

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace Matrix

/-- The derivative of a differentiable family of antisymmetric matrices is antisymmetric. -/
theorem transpose_eq_neg_of_hasDerivAt {n : Type*} {c : 𝕜 → Matrix n n 𝕜}
    (hc : ∀ s, (c s)ᵀ = -c s) {d : Matrix n n 𝕜} {t : 𝕜}
    (h : ∀ i j, HasDerivAt (fun s => c s i j) (d i j) t) : dᵀ = -d := by
  ext i j
  have e : (fun s => c s j i) = fun s => -c s i j :=
    funext fun s => apply_eq_neg_of_transpose_eq_neg (hc s) i j
  have hji := h j i
  rw [e] at hji
  rw [transpose_apply, Matrix.neg_apply]
  exact hji.unique (h i j).fun_neg

/-- The line derivatives of a field of antisymmetric matrices are antisymmetric. -/
theorem transpose_eq_neg_of_hasLineDerivAt {E n : Type*} [AddCommGroup E] [Module 𝕜 E]
    {X : E → Matrix n n 𝕜} (hX : ∀ y, (X y)ᵀ = -X y) {d : Matrix n n 𝕜} {x v : E}
    (h : ∀ i j, HasLineDerivAt 𝕜 (fun y => X y i j) (d i j) x v) : dᵀ = -d :=
  -- `HasLineDerivAt` is by definition `HasDerivAt` along the line `t ↦ x + t • v`.
  transpose_eq_neg_of_hasDerivAt (fun t => hX (x + t • v)) fun i j => h i j

end Matrix
