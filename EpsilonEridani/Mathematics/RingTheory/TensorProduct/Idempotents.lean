/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Idempotents
import EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.MapExtensions
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Tensor products of families of orthogonal idempotent endomorphisms

If `e i` (`i : ι`) are orthogonal idempotent endomorphisms of `M` and `f j` (`j : κ`) are
orthogonal idempotent endomorphisms of `N`, then the tensor products
`TensorProduct.map (e i) (f j)`, indexed by pairs `(i, j) : ι × κ`, are orthogonal idempotent
endomorphisms of `M ⊗ N`, and they are complete when both families are: the decomposition of
`M ⊗ N` into the tensor products of the summands of `M` and of `N`.

Since `TensorProduct.map (e i) (f j) = (e i ⊗ 1) * (1 ⊗ f j)` is a product of commuting
one-sided extensions, this is an instance of TauCeti's `OrthogonalIdempotents.mul_of_commute`
and `CompleteOrthogonalIdempotents.mul_of_commute`, applied to the images of the two families under
the algebra homomorphisms `Module.End.rTensorAlgHom` and `Module.End.lTensorAlgHom`.

## Main results

* `OrthogonalIdempotents.tensorProductMap`, `CompleteOrthogonalIdempotents.tensorProductMap`: the
  tensor products `TensorProduct.map (e i) (f j)` of two (complete) families of orthogonal
  idempotent endomorphisms are a (complete) family of orthogonal idempotent endomorphisms.
-/

public section

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {e : ι → Module.End R M} {f : κ → Module.End R N}

/-- The tensor products `TensorProduct.map (e i) (f j)` of two families of orthogonal idempotent
endomorphisms are a family of orthogonal idempotent endomorphisms of `M ⊗ N`, indexed by pairs. -/
theorem OrthogonalIdempotents.tensorProductMap (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) :
    OrthogonalIdempotents fun x : ι × κ ↦ TensorProduct.map (e x.1) (f x.2) := by
  simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.End.rTensorAlgHom_apply, Module.End.lTensorAlgHom_apply,
    ← Module.End.map_eq_rTensor_mul_lTensor] using
    (he.map (Module.End.rTensorAlgHom R M N).toRingHom).mul_of_commute
      (hf.map (Module.End.lTensorAlgHom R N M).toRingHom) fun i j ↦ by
        simpa using Module.End.commute_rTensor_lTensor (e i) (f j)

/-- The tensor products `TensorProduct.map (e i) (f j)` of two complete families of orthogonal
idempotent endomorphisms are a complete family of orthogonal idempotent endomorphisms of
`M ⊗ N`, indexed by pairs. -/
theorem CompleteOrthogonalIdempotents.tensorProductMap [Fintype ι] [Fintype κ]
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ TensorProduct.map (e x.1) (f x.2) := by
  simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.End.rTensorAlgHom_apply, Module.End.lTensorAlgHom_apply,
    ← Module.End.map_eq_rTensor_mul_lTensor] using
    (he.map (Module.End.rTensorAlgHom R M N).toRingHom).mul_of_commute
      (hf.map (Module.End.lTensorAlgHom R N M).toRingHom) fun i j ↦ by
        simpa using Module.End.commute_rTensor_lTensor (e i) (f j)
