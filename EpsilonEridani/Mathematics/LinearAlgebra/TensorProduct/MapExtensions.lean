/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Tensor products of endomorphisms as products of one-sided extensions

The tensor product `TensorProduct.map e g` of two endomorphisms `e` of `M` and `g` of `N` is the
product of the commuting one-sided extensions `e.rTensor N = e ⊗ 1` and `g.lTensor M = 1 ⊗ g`,
in either order. Consequently an operator acting on one factor alone transports facts about `e`
(or `g`) to `e ⊗ g`: if it commutes with `e`, its extension commutes with `e ⊗ g`, and if it acts
on the range of `e` as a scalar, its extension acts on the range of `e ⊗ g` as the same scalar.

## Main results

* `Module.End.map_eq_rTensor_mul_lTensor`, `Module.End.map_eq_lTensor_mul_rTensor`:
  `e ⊗ g = (e ⊗ 1) * (1 ⊗ g) = (1 ⊗ g) * (e ⊗ 1)`.
* `Commute.rTensor_map`, `Commute.lTensor_map`: an operator commuting with one factor of `e ⊗ g`
  commutes, extended to `M ⊗ N`, with `e ⊗ g`.
* `Module.End.rTensor_mul_map_of_mul_eq_smul`, `Module.End.lTensor_mul_map_of_mul_eq_smul`: an
  operator acting as the scalar `a` on the range of one factor acts, extended to `M ⊗ N`, as `a` on
  the range of `e ⊗ g`.
-/

public section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The tensor product `e ⊗ g` of two endomorphisms is the product `(e ⊗ 1) * (1 ⊗ g)` of their
one-sided extensions. -/
theorem Module.End.map_eq_rTensor_mul_lTensor (e : Module.End R M) (g : Module.End R N) :
    TensorProduct.map e g = e.rTensor N * g.lTensor M :=
  (LinearMap.rTensor_comp_lTensor _ e g).symm

/-- The tensor product `e ⊗ g` of two endomorphisms is the product `(1 ⊗ g) * (e ⊗ 1)` of their
one-sided extensions. -/
theorem Module.End.map_eq_lTensor_mul_rTensor (e : Module.End R M) (g : Module.End R N) :
    TensorProduct.map e g = g.lTensor M * e.rTensor N :=
  (LinearMap.lTensor_comp_rTensor _ e g).symm

/-- If `f` commutes with `e`, then `f ⊗ 1` commutes with `e ⊗ g`. -/
theorem Commute.rTensor_map {f e : Module.End R M} (g : Module.End R N) (h : Commute f e) :
    Commute (f.rTensor N) (TensorProduct.map e g) := by
  rw [Module.End.map_eq_rTensor_mul_lTensor]
  refine Commute.mul_right ?_ (Module.End.commute_rTensor_lTensor f g)
  rw [commute_iff_eq, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, h.eq]

/-- If `f` commutes with `g`, then `1 ⊗ f` commutes with `e ⊗ g`. -/
theorem Commute.lTensor_map {f g : Module.End R N} (e : Module.End R M) (h : Commute f g) :
    Commute (f.lTensor M) (TensorProduct.map e g) := by
  rw [Module.End.map_eq_lTensor_mul_rTensor]
  refine Commute.mul_right ?_ (Module.End.commute_rTensor_lTensor e f).symm
  rw [commute_iff_eq, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, h.eq]

/-- If `f` acts as the scalar `a` on the range of `e`, that is `f * e = a • e`, then `f ⊗ 1` acts
as `a` on the range of `e ⊗ g`. -/
theorem Module.End.rTensor_mul_map_of_mul_eq_smul {f e : Module.End R M} (g : Module.End R N)
    {a : R} (h : f * e = a • e) :
    f.rTensor N * TensorProduct.map e g = a • TensorProduct.map e g := by
  rw [map_eq_rTensor_mul_lTensor, ← mul_assoc, ← LinearMap.rTensor_mul, h,
    LinearMap.rTensor_smul, smul_mul_assoc]

/-- If `f` acts as the scalar `a` on the range of `g`, that is `f * g = a • g`, then `1 ⊗ f` acts
as `a` on the range of `e ⊗ g`. -/
theorem Module.End.lTensor_mul_map_of_mul_eq_smul {f g : Module.End R N} (e : Module.End R M)
    {a : R} (h : f * g = a • g) :
    f.lTensor M * TensorProduct.map e g = a • TensorProduct.map e g := by
  rw [map_eq_lTensor_mul_rTensor, ← mul_assoc, ← LinearMap.lTensor_mul, h,
    LinearMap.lTensor_smul, smul_mul_assoc]
