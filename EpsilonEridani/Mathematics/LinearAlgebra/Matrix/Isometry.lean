/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric

/-!
# Matrices preserving a bilinear form

A square matrix `Λ` preserves the bilinear form with Gram matrix `g` when `Λᵀ * g * Λ = g`.
It then also preserves the inverse form, `Λ * g⁻¹ * Λᵀ = g⁻¹`; for invertible `g` this is the
statement that raising indices with `g⁻¹` commutes with the action of `Λ`, so that the
contraction `X * g⁻¹ * Yᵀ` of two tensors with lower indices transforms as a tensor with lower
indices, and its full contraction `trace (g⁻¹ * X * g⁻¹ * Yᵀ)` is invariant.

The case `g = 1` is the orthogonal group. Rotating a family `x : ι → M` of vectors in a module by
an orthogonal matrix `A`, `x a ↦ ∑ b, A a b • x b`, leaves every sum `∑ a, B (x a) (y a)` of a
bilinear map `B` invariant. Its Lie algebra consists of the antisymmetric matrices `ωᵀ = -ω`, and
the infinitesimal rotation `x a ↦ x a + ∑ b, ω a b • x b` of both families leaves every
`∑ a, B (x a) (y a)` invariant to first order.

For sesquilinear forms the analogue of the transformed Gram matrix `Λᵀ * g * Λ` is
`Sᴴ * A * S`: transforming both arguments of `star x ⬝ᵥ A *ᵥ y` by `S` replaces `A` by it.

## Main results

- `mul_inv_mul_transpose_eq_inv`: `Λᵀ * g * Λ = g` implies `Λ * g⁻¹ * Λᵀ = g⁻¹`.
- `transpose_mul_mul_mul_inv_mul_transpose`: the contraction `X * g⁻¹ * Yᵀ` transforms as a
  tensor with two lower indices.
- `trace_inv_mul_transpose_mul_mul`: the trace `trace (g⁻¹ * X)` is invariant.
- `LinearMap.sum_bilin_sum_smul_of_mem_orthogonalGroup`: invariance of `∑ a, B (x a) (y a)`
  under an orthogonal rotation of the families `x` and `y`.
- `LinearMap.sum_bilin_sum_smul_add_sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg`: its
  infinitesimal form, for an antisymmetric `ω`.
- `LinearMap.sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg`: the vanishing of the cross term
  `∑ a, B (x a) (∑ b, ω a b • x b)` for symmetric `B` and antisymmetric `ω`.
- `Matrix.star_mulVec_dotProduct_mulVec_mulVec`: transforming both arguments of the
  sesquilinear form `star x ⬝ᵥ A *ᵥ y` by a rectangular matrix `S` replaces its matrix `A` by
  `Sᴴ * A * S`.
-/

public section

namespace EpsilonEridani

open Matrix

variable {n ι R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A matrix preserving a form with Gram matrix `g`, `Λᵀ * g * Λ = g`, also preserves the
inverse form: `Λ * g⁻¹ * Λᵀ = g⁻¹`. (For singular `g` both sides vanish, since then `g⁻¹ = 0`.) -/
theorem mul_inv_mul_transpose_eq_inv {g Λ : Matrix n n R} (hΛ : Λᵀ * g * Λ = g) :
    Λ * g⁻¹ * Λᵀ = g⁻¹ := by
  by_cases hg : IsUnit g.det
  · have h1 : Λᵀ * g * (Λ * g⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, hΛ, mul_nonsing_inv g hg]
    have h2 : Λ * g⁻¹ * (Λᵀ * g) = 1 := by
      rw [← Matrix.mul_assoc] at h1
      exact mul_eq_one_comm.mp (by simpa only [Matrix.mul_assoc] using h1)
    have h3 : Λ * g⁻¹ * Λᵀ * g = 1 := by simpa only [Matrix.mul_assoc] using h2
    exact (inv_eq_left_inv h3).symm
  · simp [nonsing_inv_apply_not_isUnit g hg]

/-- For `Λ` preserving the form `g`, the contraction `X * g⁻¹ * Yᵀ` of two tensors with lower
indices transforms as a tensor with two lower indices: transforming `X` and `Y` by
`X ↦ Λᵀ * X * Λ` transforms the contraction in the same way. -/
theorem transpose_mul_mul_mul_inv_mul_transpose {g Λ : Matrix n n R} (hΛ : Λᵀ * g * Λ = g)
    (X Y : Matrix n n R) :
    Λᵀ * X * Λ * g⁻¹ * (Λᵀ * Y * Λ)ᵀ = Λᵀ * (X * g⁻¹ * Yᵀ) * Λ := by
  calc Λᵀ * X * Λ * g⁻¹ * (Λᵀ * Y * Λ)ᵀ = Λᵀ * X * (Λ * g⁻¹ * Λᵀ) * Yᵀ * Λ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Λᵀ * (X * g⁻¹ * Yᵀ) * Λ := by
        rw [mul_inv_mul_transpose_eq_inv hΛ]; simp only [Matrix.mul_assoc]

/-- For `Λ` preserving the form `g`, the trace `trace (g⁻¹ * X)` of a tensor with two lower
indices is unchanged by `X ↦ Λᵀ * X * Λ`. -/
theorem trace_inv_mul_transpose_mul_mul {g Λ : Matrix n n R} (hΛ : Λᵀ * g * Λ = g)
    (X : Matrix n n R) :
    trace (g⁻¹ * (Λᵀ * X * Λ)) = trace (g⁻¹ * X) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_inv_mul_transpose_eq_inv hΛ]

end EpsilonEridani

namespace LinearMap

open Matrix

variable {ι R : Type*} [CommRing R]

/-- Rotating two families of vectors by the same orthogonal matrix leaves the sum of their
pairings under a bilinear map unchanged. -/
theorem sum_bilin_sum_smul_of_mem_orthogonalGroup [Fintype ι] [DecidableEq ι]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) {A : Matrix ι ι R} (hA : A ∈ orthogonalGroup ι R) (x y : ι → M) :
    ∑ a, B (∑ b, A a b • x b) (∑ c, A a c • y c) = ∑ b, B (x b) (y b) := by
  have hδ (b c : ι) : ∑ a, A a b * A a c = if b = c then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun ((mem_orthogonalGroup_iff' ι R).mp hA) b) c
  calc ∑ a, B (∑ b, A a b • x b) (∑ c, A a c • y c)
      = ∑ a, ∑ b, ∑ c, (A a b * A a c) • B (x b) (y c) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
          smul_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
    _ = ∑ b, ∑ c, (∑ a, A a b * A a c) • B (x b) (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = ∑ b, B (x b) (y b) := by simp [hδ]

/-- The infinitesimal form of `sum_bilin_sum_smul_of_mem_orthogonalGroup`: for an antisymmetric
matrix `ω`, an element of the Lie algebra of the orthogonal group, the first-order change
`∑ a, B (∑ b, ω a b • x b) (y a) + ∑ a, B (x a) (∑ c, ω a c • y c)` of `∑ a, B (x a) (y a)` under
the infinitesimal rotation `x a ↦ x a + ∑ b, ω a b • x b` of both families vanishes. -/
theorem sum_bilin_sum_smul_add_sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg [Fintype ι]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) {ω : Matrix ι ι R} (hω : ωᵀ = -ω) (x y : ι → M) :
    ∑ a, B (∑ b, ω a b • x b) (y a) + ∑ a, B (x a) (∑ c, ω a c • y c) = 0 := by
  -- exchanging the summation indices turns the first sum into the negative of the second
  rw [add_eq_zero_iff_eq_neg]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  calc ∑ a, ∑ b, ω a b • B (x b) (y a)
      = ∑ b, ∑ a, -(ω a b • B (x a) (y b)) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        rw [apply_eq_neg_of_transpose_eq_neg hω a b, neg_smul]
    _ = -∑ a, ∑ b, ω a b • B (x a) (y b) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_neg_distrib]

/-- For a symmetric bilinear map `B` and an antisymmetric matrix `ω`, the cross term
`∑ a, B (x a) (∑ b, ω a b • x b)` vanishes. Twice this cross term is the first-order change of
`∑ a, B (x a) (x a)` under the infinitesimal rotation `x a ↦ x a + ∑ b, ω a b • x b`, by
`sum_bilin_sum_smul_add_sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg`. -/
theorem sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg [Fintype ι] [Invertible (2 : R)]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) (hB : ∀ u v, B u v = B v u) {ω : Matrix ι ι R} (hω : ωᵀ = -ω)
    (x : ι → M) : ∑ a, B (x a) (∑ b, ω a b • x b) = 0 := by
  have h2 : (2 : R) • ∑ a, B (x a) (∑ b, ω a b • x b) = 0 := by
    rw [two_smul]
    simpa only [hB (∑ b, _ • x b)] using
      sum_bilin_sum_smul_add_sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg B hω x x
  rw [← invOf_smul_smul (2 : R) (∑ a, B (x a) (∑ b, ω a b • x b)), h2, smul_zero]

end LinearMap

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalSemiring R] [StarRing R]

/-- Transforming both arguments of the sesquilinear form `star x ⬝ᵥ A *ᵥ y` by a rectangular
matrix `S` replaces its matrix `A` by `Sᴴ * A * S`. -/
theorem star_mulVec_dotProduct_mulVec_mulVec (S : Matrix m n R) (A : Matrix m m R) (x y : n → R) :
    star (S *ᵥ x) ⬝ᵥ A *ᵥ (S *ᵥ y) = star x ⬝ᵥ (Sᴴ * A * S) *ᵥ y := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

end Matrix
