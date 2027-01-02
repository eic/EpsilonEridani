/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# Completing the square along the rows of a matrix

Let `W` be a symmetric square matrix and `C` a matrix whose rows span the directions along which
the square is completed. If `C * W * Cᵀ` is invertible, completing the square in the coefficients of
the rows leaves the form with matrix

`W - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C * W`,

the Schur complement `Matrix.schurCompl` of the leading block of
`fromBlocks (C * W * Cᵀ) (C * W) (W * Cᵀ) W`, here called `Matrix.rowSpanSchurCompl C W`. It
vanishes on the rows of `C`, so it is a form on the quotient by their span. The statements about
forms are for families of vectors `q e` paired by a bilinear map `B`, that is, for the sums
`∑ e, ∑ f, W e f • B (q e) (q f)`. Such sums are the exponents of Gaussian integrals in several
vector variables, where `C` parametrises the variables that are integrated out.

## Main definitions

* `Matrix.rowSpanSchurCompl`: the Schur complement left after completing the square along the rows
  of `C`.

## Main results

* `Matrix.rowSpanSchurCompl_mul_transpose` and `Matrix.mul_rowSpanSchurCompl`: the Schur complement
  annihilates the rows of `C`.
* `Matrix.sum_smul_sub_sum_inv_smul_eq_sum_rowSpanSchurCompl_smul`: completing the square.
* `Matrix.sum_smul_add_sum_smul_of_mul_transpose_eq_zero`: a form that annihilates the rows of `C`
  does not change when combinations of these rows are added.
* `Matrix.IsSymm.sum_dotProduct_mulVec_sub_smul`: for vectors that sum to zero, twice a
  symmetric form is given by its values on differences.
* `Matrix.two_smul_sum_rowSpanSchurCompl_smul`: twice the Schur-complement form for
  symmetric weights, an invertible loop block, and external vectors summing to zero.
-/

public section

open Finset

namespace Matrix

variable {ι κ ν R M N : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

section SchurCompl

variable [DecidableEq ι] [CommRing R] (C : Matrix ι κ R) (W : Matrix κ κ R)

/-- The matrix of the form `W` after completing the square along the rows of `C`: the Schur
complement of the block `C * W * Cᵀ`. It is meaningful when `C * W * Cᵀ` is invertible. -/
noncomputable def rowSpanSchurCompl : Matrix κ κ R :=
  schurCompl (fromBlocks (C * W * Cᵀ) (C * W) (W * Cᵀ) W)

/-- The Schur complement is `W - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C * W`. -/
theorem rowSpanSchurCompl_eq_sub :
    rowSpanSchurCompl C W = W - W * Cᵀ * (C * W * Cᵀ)⁻¹ * C * W := by
  rw [rowSpanSchurCompl, schurCompl_fromBlocks, Matrix.mul_assoc _ C W]

variable {C W}

/-- The Schur complement annihilates the rows of `C` on the right. -/
theorem rowSpanSchurCompl_mul_transpose (hC : IsUnit (C * W * Cᵀ).det) :
    rowSpanSchurCompl C W * Cᵀ = 0 := by
  have h : W * Cᵀ * (C * W * Cᵀ)⁻¹ * C * W * Cᵀ = W * Cᵀ * ((C * W * Cᵀ)⁻¹ * (C * W * Cᵀ)) := by
    simp only [Matrix.mul_assoc]
  rw [rowSpanSchurCompl_eq_sub, Matrix.sub_mul, h, nonsing_inv_mul _ hC, Matrix.mul_one, sub_self]

/-- The Schur complement annihilates the rows of `C` on the left. -/
theorem mul_rowSpanSchurCompl (hC : IsUnit (C * W * Cᵀ).det) : C * rowSpanSchurCompl C W = 0 := by
  have h : C * (W * Cᵀ * (C * W * Cᵀ)⁻¹ * C * W) = C * W * Cᵀ * (C * W * Cᵀ)⁻¹ * (C * W) := by
    simp only [Matrix.mul_assoc]
  rw [rowSpanSchurCompl_eq_sub, Matrix.mul_sub, h, mul_nonsing_inv _ hC, Matrix.one_mul, sub_self]

/-- The Schur complement of a symmetric matrix along the rows of `C` is symmetric. -/
theorem IsSymm.rowSpanSchurCompl (hW : W.IsSymm) (C : Matrix ι κ R) :
    (rowSpanSchurCompl C W).IsSymm := by
  simp only [IsSymm, rowSpanSchurCompl_eq_sub, transpose_sub, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hW.eq, Matrix.mul_assoc]

variable (C W)

/-- The Schur complement acts as `W` after subtracting a combination of the rows of `C`. -/
theorem rowSpanSchurCompl_mulVec (d : κ → R) :
    rowSpanSchurCompl C W *ᵥ d = W *ᵥ (d - Cᵀ *ᵥ (((C * W * Cᵀ)⁻¹ * C * W) *ᵥ d)) := by
  simp only [rowSpanSchurCompl_eq_sub, sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]

variable {W} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Completing the square.** The form with a symmetric matrix `W`, minus the square completed
along the rows of `C`, is the form of the Schur complement. -/
theorem sum_smul_sub_sum_inv_smul_eq_sum_rowSpanSchurCompl_smul (hW : W.IsSymm)
    (B : M →ₗ[R] M →ₗ[R] N) (q : κ → M) :
    ∑ e, ∑ f, W e f • B (q e) (q f) - ∑ i, ∑ j, (C * W * Cᵀ)⁻¹ i j •
        B (∑ e, (C * W) i e • q e) (∑ e, (C * W) j e • q e) =
      ∑ e, ∑ f, rowSpanSchurCompl C W e f • B (q e) (q f) := by
  have h : rowSpanSchurCompl C W = W - (C * W)ᵀ * (C * W * Cᵀ)⁻¹ * (C * W) := by
    rw [rowSpanSchurCompl_eq_sub, transpose_mul, hW.eq, Matrix.mul_assoc _ C W]
  simp only [h, Matrix.sub_apply, sub_smul, sum_sub_distrib, sum_sum_transpose_mul_mul_smul_apply]

end SchurCompl

section Form

variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (B : M →ₗ[R] M →ₗ[R] N)

/-- A form whose matrix `K` annihilates the rows of `C` on both sides does not change when
combinations of the rows of `C` are added to the vectors. -/
theorem sum_smul_add_sum_smul_of_mul_transpose_eq_zero {C : Matrix ι κ R} {K : Matrix κ κ R}
    (hKC : K * Cᵀ = 0) (hCK : C * K = 0) (q : κ → M) (ℓ : ι → M) :
    ∑ e, ∑ f, K e f • B (q e + ∑ i, C i e • ℓ i) (q f + ∑ i, C i f • ℓ i) =
      ∑ e, ∑ f, K e f • B (q e) (q f) := by
  have h0 {K' : Matrix κ κ R} (h : K' * Cᵀ = 0) (e : κ) : ∑ f, K' e f • ∑ i, C i f • ℓ i = 0 := by
    have h (i : ι) : ∑ f, K' e f * C i f = 0 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] using congrFun₂ h e i
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, h, zero_smul, sum_const_zero]
  have hr (u : κ → M) : ∑ e, ∑ f, K e f • B (u e) (∑ i, C i f • ℓ i) = 0 := by
    simp only [← map_smul, ← map_sum, h0 hKC, map_zero, sum_const_zero]
  have hl : ∑ e, ∑ f, K e f • B (∑ i, C i e • ℓ i) (q f) = 0 := by
    have h (f : κ) : ∑ e, K e f • ∑ i, C i e • ℓ i = 0 := by
      simpa only [transpose_apply] using
        h0 (K' := Kᵀ) (by rw [← transpose_mul, hCK, transpose_zero]) f
    rw [sum_comm]
    simp only [← LinearMap.map_smul₂, ← LinearMap.map_sum₂, h, LinearMap.map_zero₂, sum_const_zero]
  simp only [map_add, LinearMap.add_apply, smul_add, sum_add_distrib, hr, hl, add_zero]

/-- **Polarisation.** For vectors `p l` that sum to zero, minus twice a symmetric form at the
vectors `∑ l, D l e • p l` is the sum over `l` and `l'` of the values of its matrix at the
differences `D l' - D l` of the rows of the coefficient matrix `D`, paired with
`B (p l) (p l')`. -/
theorem IsSymm.sum_dotProduct_mulVec_sub_smul {K : Matrix κ κ R} (hK : K.IsSymm)
    (D : Matrix ν κ R) {p : ν → M} (hp : ∑ l, p l = 0) :
    ∑ l, ∑ l', ((D l' - D l) ⬝ᵥ K *ᵥ (D l' - D l)) • B (p l) (p l') =
      -(2 • ∑ e, ∑ f, K e f • B (∑ l, D l e • p l) (∑ l, D l f • p l)) := by
  have hsymm (l l' : ν) : D l' ⬝ᵥ K *ᵥ D l = D l ⬝ᵥ K *ᵥ D l' := hK.dotProduct_mulVec_comm
  have h₁ : ∑ l, ∑ l', (D l ⬝ᵥ K *ᵥ D l) • B (p l) (p l') = 0 := by
    simp only [← smul_sum, ← map_sum, hp, map_zero, smul_zero, sum_const_zero]
  have h₂ : ∑ l, ∑ l', (D l' ⬝ᵥ K *ᵥ D l') • B (p l) (p l') = 0 := by
    rw [sum_comm]
    simp only [← smul_sum, ← LinearMap.map_sum₂, hp, LinearMap.map_zero₂, smul_zero,
      sum_const_zero]
  have h := sum_sum_transpose_mul_mul_smul_apply K Dᵀ B p
  simp only [mul_mul_apply, transpose_transpose, transpose_apply] at h
  simp only [← h, mulVec_sub, sub_dotProduct, dotProduct_sub, hsymm, sub_smul, sum_sub_distrib,
    h₁, h₂]
  abel

/-- Minus twice a symmetric pairing on vectors assembled from conserved external vectors
and rows of `C` is the pairing on differences of the external coefficient rows, provided
the form annihilates the rows of `C` on both sides. -/
theorem IsSymm.two_smul_sum_smul {C : Matrix ι κ R}
    {K : Matrix κ κ R} (hK : K.IsSymm) (hKC : K * Cᵀ = 0)
    (D : Matrix ν κ R) {p : ν → M} (hp : ∑ l, p l = 0) {ℓ : ι → M} {q : κ → M}
    (hq : ∀ e, q e = ∑ l, D l e • p l + ∑ i, C i e • ℓ i) :
    2 • (∑ e, ∑ f, K e f • B (q e) (q f)) =
      -∑ l, ∑ l', ((D l' - D l) ⬝ᵥ K *ᵥ (D l' - D l)) • B (p l) (p l') := by
  have hCK : C * K = 0 := by
    simpa only [transpose_mul, transpose_transpose, hK.eq, transpose_zero] using
      congrArg Matrix.transpose hKC
  rw [hK.sum_dotProduct_mulVec_sub_smul B D hp, neg_neg]
  simp only [hq, sum_smul_add_sum_smul_of_mul_transpose_eq_zero B hKC hCK]

/-- Assume symmetric weights `W`, an invertible loop block `C * W * Cᵀ`, and external
vectors `p l` summing to zero. For vectors `q e` assembled from these external vectors and
the rows of `C`, minus twice the Schur-complement form at `q` is the sum of its values on the
row differences `D l' - D l`, paired with `B (p l) (p l')`. -/
theorem two_smul_sum_rowSpanSchurCompl_smul [DecidableEq ι] (C : Matrix ι κ R)
    (B : M →ₗ[R] M →ₗ[R] N) {W : Matrix κ κ R} (hW : W.IsSymm) (hC : IsUnit (C * W * Cᵀ).det)
    (D : Matrix ν κ R) {p : ν → M} (hp : ∑ l, p l = 0) {ℓ : ι → M} {q : κ → M}
    (hq : ∀ e, q e = ∑ l, D l e • p l + ∑ i, C i e • ℓ i) :
    2 • (∑ e, ∑ f, rowSpanSchurCompl C W e f • B (q e) (q f)) =
      -∑ l, ∑ l', ((D l' - D l) ⬝ᵥ rowSpanSchurCompl C W *ᵥ (D l' - D l)) • B (p l) (p l') :=
  (hW.rowSpanSchurCompl C).two_smul_sum_smul B (rowSpanSchurCompl_mul_transpose hC)
    D hp hq

end Form

end Matrix
