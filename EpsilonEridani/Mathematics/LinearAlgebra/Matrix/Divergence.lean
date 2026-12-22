/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The divergence of a tensor with two lower indices

A tensor with two lower indices on a spacetime with index type `n` is a matrix
`X : Matrix n n R`, and its partial derivatives at a point form a family `dX : n → Matrix n n R`
with `dX ρ = ∂_ρ X`. Raising the first index with the inverse `g⁻¹` of a metric and contracting
it with the direction of differentiation gives the divergence `∂^ρ X_{ρν} = g^{ρμ} ∂_ρ X_{μν}`.
Once the derivatives are given, this is a linear contraction, so it is stated here over any
commutative ring.

## Main definitions

* `tensorDivergence g dX`: the divergence `∂^ρ X_{ρν}` of a tensor with partial derivatives `dX`.

## Main statements

* `tensorDivergence_mul_right`: the divergence of `X_{ρα} M_{αν}` in the index `ρ` is
  `(∂^ρ X_{ρα}) M_{αν}`, the divergence of `X` contracted with the fixed matrix `M`.
* `tensorDivergence_eq_time_add_spatial`: the time term and spatial sum of the divergence
  when the inverse metric has vanishing mixed time-space entries in its time row.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix

variable {n R : Type*} [Fintype n] [CommRing R]

/-- The divergence `∂^ρ X_{ρν} = g^{ρμ} ∂_ρ X_{μν}` of a tensor `X` with two lower indices,
given its partial derivatives `dX ρ = ∂_ρ X`. -/
def tensorDivergence [DecidableEq n] (g : Matrix n n R) : (n → Matrix n n R) →ₗ[R] n → R where
  toFun dX ν := ∑ ρ, (g⁻¹ * dX ρ) ρ ν
  map_add' _ _ := by ext; simp [Matrix.mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

@[simp]
lemma tensorDivergence_apply [DecidableEq n] (g : Matrix n n R) (dX : n → Matrix n n R) (ν : n) :
    tensorDivergence g dX ν = ∑ ρ, (g⁻¹ * dX ρ) ρ ν := (rfl)

/-- When the time row of the inverse metric has vanishing spatial entries, the divergence
splits into the time term `g^{00} ∂₀ X_{0ν}` and the sum over spatial derivative directions. -/
theorem tensorDivergence_eq_time_add_spatial {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) R}
    (hg0i : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    (dX : Fin (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) R) (ν : Fin (d + 1)) :
    tensorDivergence g dX ν = g⁻¹ 0 0 * dX 0 0 ν +
      ∑ i : Fin d, ∑ κ, g⁻¹ i.succ κ * dX i.succ κ ν := by
  rw [tensorDivergence_apply, Fin.sum_univ_succ]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ (f := fun κ => g⁻¹ 0 κ * dX 0 κ ν),
    hg0i, zero_mul, Finset.sum_const_zero, add_zero]

/-- The divergence commutes with multiplication on the right by a fixed matrix: the divergence
in the index `ρ` of `X_{ρα} M_{αν}` is `(∂^ρ X_{ρα}) M_{αν}`. -/
theorem tensorDivergence_mul_right [DecidableEq n] (g : Matrix n n R) (X : n → Matrix n n R)
    (M : Matrix n n R) :
    tensorDivergence g (fun ρ => X ρ * M) = tensorDivergence g X ᵥ* M := by
  funext ν
  simp only [tensorDivergence_apply, ← Matrix.mul_assoc]
  simp only [Matrix.mul_apply (M := g⁻¹ * X _) (N := M), vecMul, dotProduct,
    tensorDivergence_apply, Finset.sum_mul]
  exact Finset.sum_comm

end EpsilonEridani
