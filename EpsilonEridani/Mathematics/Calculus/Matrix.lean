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

Along a curve, the contraction `a s * M * (b s)ᵀ` of two families of matrices obeys the product
rule, and so does its full contraction `trace (A * a s * A * (b s)ᵀ)`. A tensor field on the
coordinate space `n → 𝕜` is a function `X : (n → 𝕜) → Matrix n n 𝕜`; its partial derivatives
`∂_ρ X_{μν}` at a point `x` are the line derivatives `lineDeriv` of its entries along the
coordinate directions `Pi.single ρ 1`, and they form a family `n → Matrix n n 𝕜` indexed by the
direction of differentiation. Pointwise statements about derivatives, such as the divergence
`EpsilonEridani.tensorDivergence` of a tensor, take this family as data.

## Main definitions

* `EpsilonEridani.tensorPartialDeriv X x`: the family of partial derivatives `ρ ↦ ∂_ρ X` of `X`
  at `x`, computed by `EpsilonEridani.tensorPartialDeriv_eq_of_hasLineDerivAt`.

## Main statements

* `hasLineDerivAt_iff_hasDerivAt`: a line derivative is the derivative along the line.
* `Matrix.hasDerivAt_mul_mul_transpose_apply`: the product rule for `a s * M * (b s)ᵀ`.
* `Matrix.hasDerivAt_trace_mul_mul_mul_transpose`: the product rule for
  `trace (A * a s * A * (b s)ᵀ)`.
* `Matrix.transpose_eq_neg_of_hasDerivAt`, `Matrix.transpose_eq_neg_of_hasLineDerivAt`: the
  derivatives of an antisymmetric family of matrices are antisymmetric.
-/

public section

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A line derivative of `f` at `x` in the direction `v` is the derivative of `f` along the line
`t ↦ x + t • v` at `t = 0`. This is Mathlib's definition of `HasLineDerivAt`, stated as a lemma
so that curve statements about `HasDerivAt` can be used for it. -/
theorem hasLineDerivAt_iff_hasDerivAt {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : F} {x v : E} :
    HasLineDerivAt 𝕜 f f' x v ↔ HasDerivAt (fun t : 𝕜 => f (x + t • v)) f' 0 :=
  Iff.rfl

namespace Matrix

/-- The product rule for the contraction `a s * M * (b s)ᵀ` of two differentiable families of
matrices, entry by entry. -/
theorem hasDerivAt_mul_mul_transpose_apply {l m p q : Type*} [Fintype m] [Fintype p]
    {a : 𝕜 → Matrix l m 𝕜} {b : 𝕜 → Matrix q p 𝕜} {a' : Matrix l m 𝕜} {b' : Matrix q p 𝕜} {t : 𝕜}
    (ha : ∀ i j, HasDerivAt (fun s => a s i j) (a' i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => b s i j) (b' i j) t) (M : Matrix m p 𝕜) (i : l) (j : q) :
    HasDerivAt (fun s => (a s * M * (b s)ᵀ) i j) ((a' * M * (b t)ᵀ + a t * M * b'ᵀ) i j) t := by
  simp only [mul_apply, transpose_apply, Matrix.add_apply]
  convert HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun r _ => (ha i r).mul_const (M r k)).mul (hb j k) using 1
  rw [← Finset.sum_add_distrib]

/-- The product rule for the full contraction `trace (A * a s * A * (b s)ᵀ)` of two
differentiable families of matrices, the indices raised by `A`. -/
theorem hasDerivAt_trace_mul_mul_mul_transpose {n : Type*} [Fintype n] (A : Matrix n n 𝕜)
    {a b : 𝕜 → Matrix n n 𝕜} {a' b' : Matrix n n 𝕜} {t : 𝕜}
    (ha : ∀ i j, HasDerivAt (fun s => a s i j) (a' i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => b s i j) (b' i j) t) :
    HasDerivAt (fun s => trace (A * a s * A * (b s)ᵀ))
      (trace (A * a' * A * (b t)ᵀ) + trace (A * a t * A * b'ᵀ)) t := by
  have h (Y : Matrix n n 𝕜) : trace (A * Y) = ∑ i, ∑ j, A i j * Y j i := by
    simp only [trace, diag_apply, mul_apply]
  have e : (fun s => trace (A * a s * A * (b s)ᵀ)) =
      fun s => ∑ i, ∑ j, A i j * (a s * A * (b s)ᵀ) j i := by
    funext s
    rw [← h]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_mul_mul_transpose_apply ha hb A j i).const_mul (A i j)).congr_deriv ?_
  rw [← h, Matrix.mul_add, trace_add]
  simp only [Matrix.mul_assoc]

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
  transpose_eq_neg_of_hasDerivAt (fun t => hX (x + t • v))
    fun i j => hasLineDerivAt_iff_hasDerivAt.1 (h i j)

end Matrix

namespace EpsilonEridani

variable {n : Type*} [DecidableEq n]

/-- The partial derivatives `∂_ρ X_{μν}` at `x` of a field `X` of matrices on the coordinate space
`n → 𝕜`, taken entry by entry along the coordinate directions: `tensorPartialDeriv X x ρ = ∂_ρ X`.
Each entry is the line derivative `lineDeriv`, which is zero where it does not exist; where the
entries have line derivatives, `HasLineDerivAt.lineDeriv` computes them. -/
def tensorPartialDeriv (X : (n → 𝕜) → Matrix n n 𝕜) (x : n → 𝕜) : n → Matrix n n 𝕜 :=
  fun ρ => Matrix.of fun μ ν => lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1)

@[simp]
lemma tensorPartialDeriv_apply (X : (n → 𝕜) → Matrix n n 𝕜) (x : n → 𝕜) (ρ μ ν : n) :
    tensorPartialDeriv X x ρ μ ν = lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1) := (rfl)

/-- The partial derivative `∂_ρ X` of a field of matrices is the matrix of the line derivatives
of its entries in the coordinate direction `ρ`, whenever these exist. -/
theorem tensorPartialDeriv_eq_of_hasLineDerivAt {X : (n → 𝕜) → Matrix n n 𝕜} {x : n → 𝕜}
    {ρ : n} {d : Matrix n n 𝕜}
    (h : ∀ μ ν, HasLineDerivAt 𝕜 (fun y => X y μ ν) (d μ ν) x (Pi.single ρ 1)) :
    tensorPartialDeriv X x ρ = d := by
  ext μ ν
  exact (h μ ν).lineDeriv

end EpsilonEridani
