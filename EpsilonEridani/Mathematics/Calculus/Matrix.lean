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
square matrices, here with entries in any normed space `F` over `𝕜`.

## Main statements

* `Matrix.transpose_eq_neg_of_hasDerivAt`, `Matrix.transpose_eq_neg_of_hasLineDerivAt`: the
  derivatives of an antisymmetric family of matrices are antisymmetric.
-/

public section

noncomputable section

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open Filter Topology

namespace Matrix

/-- The derivative of a differentiable family of matrices that are antisymmetric near the
point is antisymmetric. -/
theorem transpose_eq_neg_of_hasDerivAt {n : Type*} {c : 𝕜 → Matrix n n F} {t : 𝕜}
    (hc : ∀ᶠ s in 𝓝 t, (c s)ᵀ = -c s) {d : Matrix n n F}
    (h : ∀ i j, HasDerivAt (fun s => c s i j) (d i j) t) : dᵀ = -d := by
  ext i j
  have e : (fun s => c s j i) =ᶠ[𝓝 t] fun s => -c s i j :=
    hc.mono fun s hs => apply_eq_neg_of_transpose_eq_neg hs i j
  rw [transpose_apply, Matrix.neg_apply]
  exact (h j i).unique ((h i j).fun_neg.congr_of_eventuallyEq e)

/-- The line derivatives of a field of matrices that are antisymmetric along the line near the
point are antisymmetric. -/
theorem transpose_eq_neg_of_hasLineDerivAt {E n : Type*} [AddCommGroup E] [Module 𝕜 E]
    {X : E → Matrix n n F} {x v : E} (hX : ∀ᶠ s in 𝓝 (0 : 𝕜), (X (x + s • v))ᵀ = -X (x + s • v))
    {d : Matrix n n F} (h : ∀ i j, HasLineDerivAt 𝕜 (fun y => X y i j) (d i j) x v) : dᵀ = -d :=
  -- `HasLineDerivAt` is by definition `HasDerivAt` along the line `t ↦ x + t • v`.
  transpose_eq_neg_of_hasDerivAt hX fun i j => h i j

end Matrix
