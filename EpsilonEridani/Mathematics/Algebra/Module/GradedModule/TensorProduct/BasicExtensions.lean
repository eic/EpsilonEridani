/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Linear maps on a homogeneous piece of a tensor product

The tensor product of two graded modules is graded by the total degree. Its piece of degree `n` is
spanned by the tensors `x ⊗ y` of homogeneous elements whose degrees add up to `n`, so that a linear
map is determined on this piece by its values on such tensors. Applied to the comultiplication of a
graded coalgebra, this generalises Tau Ceti's `LinearMap.convMul_apply_congr_of_mem`
(`TauCeti.Algebra.Coalgebra.Graded.Convolution`) from convolution products to arbitrary linear maps.

## Main statements

* `TauCeti.InternalGrading.apply_eq_of_mem_tensorProduct_piece`: two linear maps that agree on the
  tensors of total degree `n` agree on the piece of degree `n`.
-/

public section

open scoped TensorProduct

/-- Two linear maps out of `M ⊗ N` agree on the piece of degree `n` as soon as they agree on `x ⊗ y`
for all homogeneous `x` and `y` whose degrees add up to `n`. -/
theorem TauCeti.InternalGrading.apply_eq_of_mem_tensorProduct_piece {R M N P ι : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P]
    [Module R P] [DecidableEq ι] [Add ι] (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    {f g : M ⊗[R] N →ₗ[R] P} {n : ι} {z : M ⊗[R] N} (hz : z ∈ (G.tensorProduct H).piece n)
    (h : ∀ i j, i + j = n → ∀ x ∈ G.piece i, ∀ y ∈ H.piece j, f (x ⊗ₜ y) = g (x ⊗ₜ y)) :
    f z = g z :=
  LinearMap.mem_eqLocus.mp (G.tensorProduct_piece_le_of_add_eq H (C := LinearMap.eqLocus f g)
    (fun i j hij x hx y hy => LinearMap.mem_eqLocus.mpr (h i j hij x hx y hy)) hz)
