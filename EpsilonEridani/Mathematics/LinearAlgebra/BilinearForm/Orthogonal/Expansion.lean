/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Expansion and trace in an orthogonal basis of non-null vectors

Let `b` be a basis of a vector space that is orthogonal for a bilinear form `g`, with
`g (b i) (b i) ≠ 0` for every `i`. The coordinates of a vector `v` are then
`g (b i) v / g (b i) (b i)`, and the trace of an endomorphism `A` is
`∑ i, g (b i) (A (b i)) / g (b i) (b i)`. For an inner product and an orthonormal basis these are
the usual formulas; here the form need not be definite. Symmetry is not a hypothesis because a form
with an orthogonal basis is symmetric (`LinearMap.BilinForm.iIsOrtho.isSymm`).

## Main statements

* `LinearMap.BilinForm.iIsOrtho.exists_basis_coe_eq`: as many orthogonal non-null vectors as the
  dimension form a basis.
* `LinearMap.BilinForm.iIsOrtho.basis_repr_apply`: the coordinate of a vector along a non-null
  basis vector.
* `LinearMap.BilinForm.iIsOrtho.sum_div_smul_basis`: the expansion of a vector.
* `LinearMap.BilinForm.iIsOrtho.trace_eq_sum_div`: the trace of an endomorphism.
-/

public section

namespace LinearMap.BilinForm

open Module (Basis End)

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {g : LinearMap.BilinForm K V} {b : Basis ι K V}

/-- As many pairwise orthogonal non-null vectors as the dimension of the space form a basis. -/
lemma iIsOrtho.exists_basis_coe_eq [Fintype ι] [Nonempty ι] {u : ι → V} (hu : g.iIsOrtho u)
    (hu₀ : ∀ i, g (u i) (u i) ≠ 0) (hcard : Fintype.card ι = Module.finrank K V) :
    ∃ b : Basis ι K V, ⇑b = u :=
  ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_iIsOrtho hu hu₀) hcard⟩

/-- The coordinate of a vector along a non-null member of an orthogonal basis. -/
lemma iIsOrtho.basis_repr_apply (hb : g.iIsOrtho b) {i : ι} (hi : g (b i) (b i) ≠ 0) (v : V) :
    b.repr v i = g (b i) v / g (b i) (b i) := by
  rw [hb.apply_basis_left i v, mul_div_cancel_right₀ _ hi]

/-- The expansion of a vector in an orthogonal basis of non-null vectors. -/
lemma iIsOrtho.sum_div_smul_basis [Fintype ι] (hb : g.iIsOrtho b)
    (hb₀ : ∀ i, g (b i) (b i) ≠ 0) (v : V) :
    ∑ i, (g (b i) v / g (b i) (b i)) • b i = v := by
  simp only [← hb.basis_repr_apply (hb₀ _), b.sum_repr]

/-- The trace of an endomorphism in an orthogonal basis of non-null vectors. -/
theorem iIsOrtho.trace_eq_sum_div [Fintype ι] (hb : g.iIsOrtho b)
    (hb₀ : ∀ i, g (b i) (b i) ≠ 0) (A : End K V) :
    LinearMap.trace K V A = ∑ i, g (b i) (A (b i)) / g (b i) (b i) := by
  classical
  simp only [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, hb.basis_repr_apply (hb₀ _)]

end LinearMap.BilinForm
