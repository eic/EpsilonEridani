/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Idempotents
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Tensor products of families of orthogonal idempotents

If `e i` (`i : ι`) are orthogonal idempotent endomorphisms of `M` and `f j` (`j : κ`) are
orthogonal idempotent endomorphisms of `N`, then the tensor products `e i ⊗ f j`, indexed by pairs
`(i, j) : ι × κ`, are orthogonal idempotent endomorphisms of `M ⊗ N`, and they are complete when
both families are. This is the decomposition of `M ⊗ N` into the tensor products of the summands
of `M` and of `N`.

The proof writes `e i ⊗ f j` as the product `(e i).rTensor N * (f j).lTensor M` of two commuting
endomorphisms (`Module.End.map_eq_rTensor_mul_lTensor`) and applies
`CompleteOrthogonalIdempotents.mul_of_commute`.

## Main results

* `Module.End.map_eq_rTensor_mul_lTensor`, `Module.End.map_eq_lTensor_mul_rTensor`: the tensor
  product `f ⊗ g` of two endomorphisms is the product, in either order, of `f ⊗ 1` and `1 ⊗ g`.

* `OrthogonalIdempotents.tensorProductMap`: the tensor products of two families of orthogonal
  idempotents are orthogonal idempotents.
* `CompleteOrthogonalIdempotents.tensorProductMap`: the tensor products of two complete families
  of orthogonal idempotents are a complete family of orthogonal idempotents.
-/

public section

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {e : ι → Module.End R M} {f : κ → Module.End R N}

/-- The tensor product `f ⊗ g` of two endomorphisms is the product `(f ⊗ 1) * (1 ⊗ g)` of their
one-sided extensions. -/
theorem Module.End.map_eq_rTensor_mul_lTensor (f : Module.End R M) (g : Module.End R N) :
    TensorProduct.map f g = f.rTensor N * g.lTensor M :=
  (LinearMap.rTensor_comp_lTensor _ f g).symm

/-- The tensor product `f ⊗ g` of two endomorphisms is the product `(1 ⊗ g) * (f ⊗ 1)` of their
one-sided extensions. -/
theorem Module.End.map_eq_lTensor_mul_rTensor (f : Module.End R M) (g : Module.End R N) :
    TensorProduct.map f g = g.lTensor M * f.rTensor N :=
  (LinearMap.lTensor_comp_rTensor _ f g).symm

/-- The tensor products `TensorProduct.map (e i) (f j)` of two families of orthogonal idempotent
endomorphisms are a family of orthogonal idempotent endomorphisms of `M ⊗ N`, indexed by pairs. -/
theorem OrthogonalIdempotents.tensorProductMap (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) :
    OrthogonalIdempotents fun x : ι × κ ↦ TensorProduct.map (e x.1) (f x.2) := by
  simp_rw [Module.End.map_eq_rTensor_mul_lTensor]
  exact (he.map (Module.End.rTensorAlgHom R M N).toRingHom).mul_of_commute
    (hf.map (Module.End.lTensorAlgHom R N M).toRingHom)
    fun _ _ ↦ Module.End.commute_rTensor_lTensor _ _

/-- The tensor products `TensorProduct.map (e i) (f j)` of two complete families of orthogonal
idempotent endomorphisms are a complete family of orthogonal idempotent endomorphisms of
`M ⊗ N`, indexed by pairs. -/
theorem CompleteOrthogonalIdempotents.tensorProductMap [Fintype ι] [Fintype κ]
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ TensorProduct.map (e x.1) (f x.2) := by
  simp_rw [Module.End.map_eq_rTensor_mul_lTensor]
  exact (he.map (Module.End.rTensorAlgHom R M N).toRingHom).mul_of_commute
    (hf.map (Module.End.lTensorAlgHom R N M).toRingHom)
    fun _ _ ↦ Module.End.commute_rTensor_lTensor _ _
