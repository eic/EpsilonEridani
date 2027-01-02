/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Matrix powers and sums of dot products

If the off-diagonal entries of row `i` of a square matrix `A` vanish, then row `i` of every power
`A ^ k` is `A i i ^ k` on the diagonal and zero elsewhere
(`Matrix.pow_apply_of_row_apply_eq_zero_of_ne`). This is the algebraic input to the entrywise
computation of the matrix exponential of such a matrix. The lemma `Matrix.sum_sum_mul_dotProduct`
expresses weighted sums of dot products by summing first over the dot-product index.
`Matrix.mulVec_comp_of_injective` computes selected rows of a matrix-vector product using only
columns in the range of an injection when the selected rows vanish elsewhere. It is the vector
analogue of TauCeti's `Matrix.submatrix_mul_of_injective`. An involution of the index type moves
across a dot product (`Function.Involutive.comp_dotProduct`), the involutive case of Mathlib's
`Matrix.comp_equiv_symm_dotProduct`. Over a commutative star ring the conjugate of a matrix-vector
product is the product of the conjugates (`Matrix.star_mulVec_eq_map_mulVec`).
-/

public section

namespace Matrix

/-- If the off-diagonal entries of row `i` of `A` vanish, row `i` of `A ^ k` is `A i i ^ k` on
the diagonal and zero elsewhere. -/
theorem pow_apply_of_row_apply_eq_zero_of_ne {m R : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] {A : Matrix m m R} {i : m}
    (h : ∀ j, j ≠ i → A i j = 0) (k : ℕ) (j : m) :
    (A ^ k) i j = if i = j then A i i ^ k else 0 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply]
  | succ k ih =>
    -- only the diagonal entry of row `i` of `A` contributes to row `i` of `A * A ^ k`
    have hrow (l : m) (_ : l ∈ Finset.univ) (hl : l ≠ i) : A i l * (A ^ k) l j = 0 := by
      rw [h l hl, zero_mul]
    have hmul : (A * A ^ k) i j = A i i * (A ^ k) i j :=
      Matrix.mul_apply.trans (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) hrow)
    rw [pow_succ' A k, hmul, ih, mul_ite, mul_zero, pow_succ' (A i i) k]

/-- A weighted double sum of dot products can be expanded with the dot-product index as the
outer summation index. -/
theorem sum_sum_mul_dotProduct {m n ι R : Type*} [Fintype m] [Fintype n] [Fintype ι]
    [NonUnitalSemiring R] (u v : m → n → ι → R) (w : Matrix m n R) :
    (∑ i, ∑ j, w i j * (u i j ⬝ᵥ v i j)) =
      ∑ a, ∑ i, ∑ j, w i j * u i j a * v i j a := by
  simp only [dotProduct, Finset.mul_sum, mul_assoc]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Selected rows of a matrix-vector product can be computed through the columns in the range
of an injection if those rows vanish outside its range. -/
theorem mulVec_comp_of_injective {m n l o R : Type*} [Fintype n] [Fintype o]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (v : n → R) (f : l → m) (e : o → n)
    (he : Function.Injective e) (hA : ∀ i j, j ∉ Set.range e → A (f i) j = 0) :
    (A *ᵥ v) ∘ f = A.submatrix f e *ᵥ (v ∘ e) := by
  funext i
  simp only [Function.comp_apply, mulVec_apply_eq_sum, submatrix_apply]
  exact (Fintype.sum_of_injective e he _ _ (fun j hj => by rw [hA i j hj, zero_mul])
    (fun _ => rfl)).symm

/-- Conjugating a matrix-vector product conjugates both factors: `RingHom.map_mulVec` for
`starRingEnd R`. `Matrix.star_mulVec` writes the same vector as `star v ᵥ* Aᴴ`. -/
theorem star_mulVec_eq_map_mulVec {m n R : Type*} [Fintype n] [CommSemiring R] [StarRing R]
    (A : Matrix m n R) (v : n → R) : star (A *ᵥ v) = A.map (starRingEnd R) *ᵥ star v :=
  funext (RingHom.map_mulVec (starRingEnd R) A v)

end Matrix

namespace EpsilonEridani

open Matrix in
/-- Dual changes of coordinates preserve the bilinear pairing. -/
theorem dotProduct_mulVec_eq_of_transpose_mul_eq_one {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommSemiring R] {U V : Matrix ι ι R}
    (h : Uᵀ * V = 1) (c m : ι → R) :
    (U *ᵥ c) ⬝ᵥ (V *ᵥ m) = c ⬝ᵥ m := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    h, Matrix.one_mulVec]

end EpsilonEridani

open Matrix in
/-- An involution `σ` of the index type moves across a dot product:
`w ∘ σ ⬝ᵥ ρ = w ⬝ᵥ ρ ∘ σ`. -/
theorem Function.Involutive.comp_dotProduct {n R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] {σ : n → n} (hσ : Function.Involutive σ) (w ρ : n → R) :
    w ∘ σ ⬝ᵥ ρ = w ⬝ᵥ ρ ∘ σ := by
  simpa using comp_equiv_symm_dotProduct w ρ (hσ.toPerm σ)
