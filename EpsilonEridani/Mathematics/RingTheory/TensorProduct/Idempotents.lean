/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Idempotents

/-!
# Tensor products of families of orthogonal idempotents

If `e i` (`i : ι`) are orthogonal idempotents of an `R`-algebra `A` and `f j` (`j : κ`) are
orthogonal idempotents of an `R`-algebra `B`, then the pure tensors `e i ⊗ₜ f j`, indexed by pairs
`(i, j) : ι × κ`, are orthogonal idempotents of `A ⊗[R] B`, and they are complete when both
families are.

Applied to `A = Module.End R M` and `B = Module.End R N` through `Module.endTensorEndAlgHom`, this
says that the tensor products `TensorProduct.map (e i) (f j)` of two (complete) families of
orthogonal idempotent endomorphisms are a (complete) family of orthogonal idempotent endomorphisms
of `M ⊗ N`: the decomposition of `M ⊗ N` into the tensor products of the summands of `M` and of
`N`.

## Main results

* `OrthogonalIdempotents.tmul`, `CompleteOrthogonalIdempotents.tmul`: the pure tensors of two
  (complete) families of orthogonal idempotents are a (complete) family of orthogonal idempotents.
* `OrthogonalIdempotents.tensorProductMap`, `CompleteOrthogonalIdempotents.tensorProductMap`: the
  same for the tensor products `TensorProduct.map (e i) (f j)` of endomorphisms.
-/

public section

open TensorProduct

section Algebra

variable {R A B ι κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] {e : ι → A} {f : κ → B}

/-- The pure tensors `e i ⊗ₜ f j` of two families of orthogonal idempotents are a family of
orthogonal idempotents of `A ⊗[R] B`, indexed by pairs. -/
theorem OrthogonalIdempotents.tmul (he : OrthogonalIdempotents e) (hf : OrthogonalIdempotents f) :
    OrthogonalIdempotents fun x : ι × κ ↦ e x.1 ⊗ₜ[R] f x.2 where
  idem x := by
    rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, (he.idem x.1).eq, (hf.idem x.2).eq]
  ortho x y hxy := by
    dsimp only
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    by_cases h₁ : x.1 = y.1
    · rw [hf.ortho fun h₂ ↦ hxy (Prod.ext h₁ h₂), tmul_zero]
    · rw [he.ortho h₁, zero_tmul]

/-- The pure tensors `e i ⊗ₜ f j` of two complete families of orthogonal idempotents are a
complete family of orthogonal idempotents of `A ⊗[R] B`, indexed by pairs. -/
theorem CompleteOrthogonalIdempotents.tmul [Fintype ι] [Fintype κ]
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ e x.1 ⊗ₜ[R] f x.2 where
  __ := he.toOrthogonalIdempotents.tmul hf.toOrthogonalIdempotents
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← tmul_sum, ← sum_tmul, he.complete, hf.complete, Algebra.TensorProduct.one_def]

end Algebra

section Module

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {e : ι → Module.End R M} {f : κ → Module.End R N}

/-- The tensor products `TensorProduct.map (e i) (f j)` of two families of orthogonal idempotent
endomorphisms are a family of orthogonal idempotent endomorphisms of `M ⊗ N`, indexed by pairs. -/
theorem OrthogonalIdempotents.tensorProductMap (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) :
    OrthogonalIdempotents fun x : ι × κ ↦ TensorProduct.map (e x.1) (f x.2) := by
  simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_eq] using
    (he.tmul (R := R) hf).map (Module.endTensorEndAlgHom (S := R) (A := R)).toRingHom

/-- The tensor products `TensorProduct.map (e i) (f j)` of two complete families of orthogonal
idempotent endomorphisms are a complete family of orthogonal idempotent endomorphisms of
`M ⊗ N`, indexed by pairs. -/
theorem CompleteOrthogonalIdempotents.tensorProductMap [Fintype ι] [Fintype κ]
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ TensorProduct.map (e x.1) (f x.2) := by
  simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_eq] using
    (he.tmul (R := R) hf).map (Module.endTensorEndAlgHom (S := R) (A := R)).toRingHom

end Module
