/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Trace

/-!
# Expansion and trace in an orthogonal basis of non-null vectors

Let `b` be a basis of a vector space that is orthogonal for a bilinear form `g`, with
`g (b i) (b i) ≠ 0` for every `i`. The coordinates of a vector `v` are then
`g (b i) v / g (b i) (b i)`, and the trace of an endomorphism `A` is
`∑ i, g (b i) (A (b i)) / g (b i) (b i)`. For an inner product and an orthonormal basis these are
the usual formulas; here the form need be neither symmetric nor definite.

## Main statements

* `LinearMap.BilinForm.iIsOrtho.basis_repr_apply`: the coordinates of a vector.
* `LinearMap.BilinForm.iIsOrtho.sum_div_smul_basis`: the expansion of a vector.
* `LinearMap.BilinForm.iIsOrtho.trace_eq_sum_div`: the trace of an endomorphism.
-/

public section

namespace LinearMap.BilinForm

open Module (Basis End)

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {g : LinearMap.BilinForm K V} {b : Basis ι K V}

/-- The coordinates of a vector in an orthogonal basis of non-null vectors. -/
lemma iIsOrtho.basis_repr_apply [Finite ι] (hb : g.iIsOrtho b) (hb₀ : ∀ i, g (b i) (b i) ≠ 0)
    (v : V) (i : ι) : b.repr v i = g (b i) v / g (b i) (b i) := by
  have := Fintype.ofFinite ι
  have h : g (b i) v = b.repr v i * g (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, Finset.sum_eq_single i, map_smul, smul_eq_mul]
    · intro j _ hji
      rw [map_smul, iIsOrtho_def.mp hb i j hji.symm, smul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  rw [h, mul_div_cancel_right₀ _ (hb₀ i)]

/-- The expansion of a vector in an orthogonal basis of non-null vectors. -/
lemma iIsOrtho.sum_div_smul_basis [Fintype ι] (hb : g.iIsOrtho b)
    (hb₀ : ∀ i, g (b i) (b i) ≠ 0) (v : V) :
    ∑ i, (g (b i) v / g (b i) (b i)) • b i = v := by
  simp only [← hb.basis_repr_apply hb₀, b.sum_repr]

/-- The trace of an endomorphism in an orthogonal basis of non-null vectors. -/
theorem iIsOrtho.trace_eq_sum_div [Fintype ι] (hb : g.iIsOrtho b)
    (hb₀ : ∀ i, g (b i) (b i) ≠ 0) (A : End K V) :
    LinearMap.trace K V A = ∑ i, g (b i) (A (b i)) / g (b i) (b i) := by
  classical
  simp only [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, hb.basis_repr_apply hb₀]

end LinearMap.BilinForm
