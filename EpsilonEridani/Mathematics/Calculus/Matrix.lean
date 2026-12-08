/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric

/-!
# Entrywise calculus of matrices

Matrices carry no default norm, so derivatives of matrix-valued functions are taken entry by
entry. This file collects the entrywise rules used for tensors with two lower indices, which are
matrices `Matrix n n 𝕜`.

Along a curve, the product `a s * b s` of two families of matrices obeys the product rule entry
by entry, and so do the contraction `a s * M * (b s)ᵀ` and its full contraction
`trace (C * a s * M * (b s)ᵀ)` with constant matrices `C` and `M`.

## Main statements

* `Matrix.hasDerivAt_mul_apply`: the product rule for `a s * b s`.
* `Matrix.hasDerivAt_mul_mul_transpose_apply`: the product rule for `a s * M * (b s)ᵀ`.
* `Matrix.hasDerivAt_trace_mul_mul_mul_transpose`: the product rule for
  `trace (C * a s * M * (b s)ᵀ)`.
* `Matrix.transpose_eq_neg_of_hasDerivAt`, `Matrix.transpose_eq_neg_of_hasLineDerivAt`: the
  derivatives of an antisymmetric family of matrices are antisymmetric.
-/

public section

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace Matrix

/-- The product rule for two differentiable families of matrices, entry by entry. -/
theorem hasDerivAt_mul_apply {l m p : Type*} [Fintype m] {a : 𝕜 → Matrix l m 𝕜}
    {b : 𝕜 → Matrix m p 𝕜} {a' : Matrix l m 𝕜} {b' : Matrix m p 𝕜} {t : 𝕜}
    (ha : ∀ i j, HasDerivAt (fun s => a s i j) (a' i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => b s i j) (b' i j) t) (i : l) (j : p) :
    HasDerivAt (fun s => (a s * b s) i j) ((a' * b t + a t * b') i j) t := by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha i k).mul (hb k j)

/-- The product rule for the contraction `a s * M * (b s)ᵀ` of two differentiable families of
matrices, entry by entry. -/
theorem hasDerivAt_mul_mul_transpose_apply {l m p q : Type*} [Fintype m] [Fintype p]
    {a : 𝕜 → Matrix l m 𝕜} {b : 𝕜 → Matrix q p 𝕜} {a' : Matrix l m 𝕜} {b' : Matrix q p 𝕜} {t : 𝕜}
    (ha : ∀ i j, HasDerivAt (fun s => a s i j) (a' i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => b s i j) (b' i j) t) (M : Matrix m p 𝕜) (i : l) (j : q) :
    HasDerivAt (fun s => (a s * M * (b s)ᵀ) i j) ((a' * M * (b t)ᵀ + a t * M * b'ᵀ) i j) t := by
  have haM (i : l) (j : p) : HasDerivAt (fun s => (a s * M) i j) ((a' * M) i j) t := by
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_mul_apply (b := fun _ => M) (b' := 0) ha (fun i j => hasDerivAt_const t (M i j))
        i j
  exact hasDerivAt_mul_apply haM (fun i j => hb j i) i j

/-- The product rule for the full contraction `trace (C * a s * M * (b s)ᵀ)` of two
differentiable families of matrices with constant matrices `C` and `M`. -/
theorem hasDerivAt_trace_mul_mul_mul_transpose {l m n p : Type*} [Fintype l] [Fintype m]
    [Fintype n] [Fintype p] (C : Matrix n l 𝕜) (M : Matrix m p 𝕜) {a : 𝕜 → Matrix l m 𝕜}
    {b : 𝕜 → Matrix n p 𝕜} {a' : Matrix l m 𝕜} {b' : Matrix n p 𝕜} {t : 𝕜}
    (ha : ∀ i j, HasDerivAt (fun s => a s i j) (a' i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => b s i j) (b' i j) t) :
    HasDerivAt (fun s => trace (C * a s * M * (b s)ᵀ))
      (trace (C * a' * M * (b t)ᵀ) + trace (C * a t * M * b'ᵀ)) t := by
  have hCY (i j : n) : HasDerivAt (fun s => (C * (a s * M * (b s)ᵀ)) i j)
      ((C * (a' * M * (b t)ᵀ + a t * M * b'ᵀ)) i j) t := by
    simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_mul_apply (a := fun _ => C) (a' := 0)
      (fun i j => hasDerivAt_const t (C i j)) (hasDerivAt_mul_mul_transpose_apply ha hb M) i j
  have e : (fun s => trace (C * a s * M * (b s)ᵀ)) =
      fun s => ∑ i, (C * (a s * M * (b s)ᵀ)) i i := by
    funext s
    simp only [trace, diag_apply, Matrix.mul_assoc]
  rw [e]
  refine (HasDerivAt.fun_sum fun i _ => hCY i i).congr_deriv ?_
  simp only [Matrix.mul_add, Matrix.add_apply, Finset.sum_add_distrib, trace, diag_apply,
    Matrix.mul_assoc]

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
