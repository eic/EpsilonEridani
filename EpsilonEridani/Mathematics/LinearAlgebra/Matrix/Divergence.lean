/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric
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

* `tensorDivergence_mul_inv_mul_transpose`: the divergence of `X_{ρα} g^{αβ} Y_{νβ}` in the index
  `ρ` is `Y_{να} g^{αβ} ∂^ρ X_{ρβ}`, the contraction of `Y` with the divergence of `X`.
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

/-- The divergence in the index `ρ` of the contraction `X_{ρα} g^{αβ} Y_{νβ}` of a family `X ρ`
with a fixed tensor `Y` is the contraction of `Y` with the divergence of `X`,
`∂^ρ (X_{ρα} g^{αβ} Y_{νβ}) = Y_{να} g^{αβ} ∂^ρ X_{ρβ}`, for a symmetric inverse metric. -/
theorem tensorDivergence_mul_inv_mul_transpose [DecidableEq n] {g : Matrix n n R}
    (hg : g⁻¹.IsSymm) (X : n → Matrix n n R) (Y : Matrix n n R) :
    tensorDivergence g (fun ρ => X ρ * g⁻¹ * Yᵀ) = Y *ᵥ g⁻¹ *ᵥ tensorDivergence g X := by
  funext ν
  have e (ρ : n) : g⁻¹ * (X ρ * g⁻¹ * Yᵀ) = (g⁻¹ * X ρ) * (g⁻¹ * Yᵀ) := by
    simp only [Matrix.mul_assoc]
  have hT (β : n) : (g⁻¹ * Yᵀ) β ν = (Y * g⁻¹) ν β := by
    rw [← transpose_apply (g⁻¹ * Yᵀ), transpose_mul, transpose_transpose, hg.eq]
  rw [mulVec_mulVec, tensorDivergence_apply]
  simp only [e, mul_apply (M := g⁻¹ * X _) (N := g⁻¹ * Yᵀ), hT, mulVec, dotProduct,
    tensorDivergence_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end EpsilonEridani
