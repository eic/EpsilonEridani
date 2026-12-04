/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# The divergence of a tensor with two lower indices

A tensor with two lower indices on a spacetime with index type `n` is a matrix
`X : Matrix n n R`, and its partial derivatives at a point form a family `dX : n → Matrix n n R`
with `dX ρ = ∂_ρ X`. Raising the first index with the inverse `g⁻¹` of a metric and contracting
it with the direction of differentiation gives the divergence `∂^ρ X_{ρν} = g^{ρμ} ∂_ρ X_{μν}`.
Once the derivatives are given, this is a linear contraction, so it is stated here over any
commutative ring.

A field strength is antisymmetric, and when it is derived from a potential its partial derivatives
`G ρ = ∂_ρ F` obey the Bianchi identity `G_{ρμν} + G_{μνρ} + G_{νρμ} = 0`. Contracted with an
antisymmetric tensor, the identity exchanges the index of differentiation with an index of `F`;
this is the step that turns the divergence of an energy-momentum tensor into a force density.

## Main definitions

* `tensorDivergence g dX`: the divergence `∂^ρ X_{ρν}` of a tensor with partial derivatives `dX`.
* `forceDensity g F J`: the force density `F_{να} g^{αβ} J_β` of a field strength `F` on a
  current `J`.

## Main statements

* `tensorDivergence_mul_inv_mul_transpose`: the divergence of `X_{ρα} g^{αβ} Y_{νβ}` in the index
  `ρ` is the force density of `Y` on the divergence of `X`.
* `sum_sum_mul_eq_two_mul_of_bianchi`: the Bianchi identity contracted with an antisymmetric `P`,
  `P^{ρβ} G_{νρβ} = 2 P^{ρβ} G_{ρνβ}`.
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

/-- The force density `f_ν = F_{να} g^{αβ} J_β` that a field strength `F` with lower indices
exerts on a current `J` with a lower index. For the electromagnetic field strength and the
electric current it is the Lorentz force density `F_{να} J^α`. -/
def forceDensity [DecidableEq n] (g F : Matrix n n R) (J : n → R) : n → R :=
  F *ᵥ g⁻¹ *ᵥ J

@[simp]
lemma forceDensity_def [DecidableEq n] (g F : Matrix n n R) (J : n → R) :
    forceDensity g F J = F *ᵥ g⁻¹ *ᵥ J := (rfl)

/-- The divergence in the index `ρ` of the contraction `X_{ρα} g^{αβ} Y_{νβ}` of a family `X ρ`
with a fixed tensor `Y` is the force density of `Y` on the divergence of `X`,
`∂^ρ (X_{ρα} g^{αβ} Y_{νβ}) = Y_{να} g^{αβ} ∂^ρ X_{ρβ}`, for a symmetric inverse metric. -/
theorem tensorDivergence_mul_inv_mul_transpose [DecidableEq n] {g : Matrix n n R}
    (hg : g⁻¹.IsSymm) (X : n → Matrix n n R) (Y : Matrix n n R) :
    tensorDivergence g (fun ρ => X ρ * g⁻¹ * Yᵀ) = forceDensity g Y (tensorDivergence g X) := by
  funext ν
  have e (ρ : n) : g⁻¹ * (X ρ * g⁻¹ * Yᵀ) = (g⁻¹ * X ρ) * (g⁻¹ * Yᵀ) := by
    simp only [Matrix.mul_assoc]
  have hT (β : n) : (g⁻¹ * Yᵀ) β ν = (Y * g⁻¹) ν β := by
    rw [← transpose_apply (g⁻¹ * Yᵀ), transpose_mul, transpose_transpose, hg.eq]
  rw [forceDensity_def, mulVec_mulVec, tensorDivergence_apply]
  simp only [e, mul_apply (M := g⁻¹ * X _) (N := g⁻¹ * Yᵀ), hT, mulVec, dotProduct,
    tensorDivergence_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The Bianchi identity contracted with an antisymmetric tensor. If `P` is antisymmetric and the
antisymmetric matrices `G ρ` obey `G_{ρμν} + G_{μνρ} + G_{νρμ} = 0`, then
`P^{ρβ} G_{νρβ} = 2 P^{ρβ} G_{ρνβ}`. For `P = F^{ρβ}` and the derivatives `G ρ = ∂_ρ F` of a field
strength derived from a potential, this is `F^{ρβ} ∂_ν F_{ρβ} = 2 F^{ρβ} ∂_ρ F_{νβ}`. -/
theorem sum_sum_mul_eq_two_mul_of_bianchi {P : Matrix n n R} (hP : Pᵀ = -P)
    {G : n → Matrix n n R} (hG : ∀ ρ, (G ρ)ᵀ = -G ρ)
    (hbianchi : ∀ ρ μ ν, G ρ μ ν + G μ ν ρ + G ν ρ μ = 0) (ν : n) :
    ∑ ρ, ∑ β, P ρ β * G ν ρ β = 2 * ∑ ρ, ∑ β, P ρ β * G ρ ν β := by
  -- by the Bianchi identity and antisymmetry, `G_{νρβ} = G_{ρνβ} - G_{βνρ}`
  have h1 (ρ β : n) : G ν ρ β = G ρ ν β - G β ν ρ := by
    linear_combination hbianchi ρ β ν - apply_eq_neg_of_transpose_eq_neg (hG ρ) ν β
  -- and the second term is the first with `ρ ↔ β`, which reverses the sign of `P`
  have h3 : ∑ ρ, ∑ β, P ρ β * G β ν ρ = -∑ ρ, ∑ β, P ρ β * G ρ ν β := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [apply_eq_neg_of_transpose_eq_neg hP β ρ]
    ring
  have h4 : ∑ ρ, ∑ β, P ρ β * G ν ρ β = ∑ ρ, ∑ β, (P ρ β * G ρ ν β - P ρ β * G β ν ρ) :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun β _ => by rw [h1, mul_sub]
  simp only [h4, Finset.sum_sub_distrib, h3]
  ring

end EpsilonEridani
