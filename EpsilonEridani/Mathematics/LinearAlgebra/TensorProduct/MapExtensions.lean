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
in either order. Tensor products of endomorphisms transport facts factorwise: if `f` commutes with
`e` and `f'` with `g`, then `f ⊗ f'` commutes with `e ⊗ g`, and if `f` and `f'` act on the ranges
of `e` and `g` as the scalars `a` and `b`, then `f ⊗ f'` acts on the range of `e ⊗ g` as `a * b`.
Taking one factor to be the identity, an operator acting on one factor alone transports facts
about `e` (or `g`) to `e ⊗ g`.

## Main results

* `Module.End.map_eq_rTensor_mul_lTensor`, `Module.End.map_eq_lTensor_mul_rTensor`:
  `e ⊗ g = (e ⊗ 1) * (1 ⊗ g) = (1 ⊗ g) * (e ⊗ 1)`.
* `Commute.tensorProductMap`: if `f` commutes with `e` and `f'` with `g`, then `f ⊗ f'` commutes
  with `e ⊗ g`; `Commute.rTensor_map`, `Commute.lTensor_map` are its one-factor cases.
* `Module.End.map_mul_map_of_mul_eq_smul`: if `f * e = a • e` and `f' * g = b • g`, then
  `(f ⊗ f') * (e ⊗ g) = (a * b) • (e ⊗ g)`; `Module.End.rTensor_mul_map_of_mul_eq_smul`,
  `Module.End.lTensor_mul_map_of_mul_eq_smul` are its one-factor cases.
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

/-- If `f` commutes with `e` and `f'` commutes with `g`, then `f ⊗ f'` commutes with `e ⊗ g`. -/
theorem Commute.tensorProductMap {f e : Module.End R M} {f' g : Module.End R N}
    (h₁ : Commute f e) (h₂ : Commute f' g) :
    Commute (TensorProduct.map f f') (TensorProduct.map e g) := by
  rw [commute_iff_eq, ← TensorProduct.map_mul, ← TensorProduct.map_mul, h₁.eq, h₂.eq]

/-- If `f` commutes with `e`, then `f ⊗ 1` commutes with `e ⊗ g`. -/
theorem Commute.rTensor_map {f e : Module.End R M} (g : Module.End R N) (h : Commute f e) :
    Commute (f.rTensor N) (TensorProduct.map e g) := by
  rw [LinearMap.rTensor_def, ← Module.End.one_eq_id]
  exact h.tensorProductMap (Commute.one_left g)

/-- If `f` commutes with `g`, then `1 ⊗ f` commutes with `e ⊗ g`. -/
theorem Commute.lTensor_map {f g : Module.End R N} (e : Module.End R M) (h : Commute f g) :
    Commute (f.lTensor M) (TensorProduct.map e g) := by
  rw [LinearMap.lTensor_def, ← Module.End.one_eq_id]
  exact (Commute.one_left e).tensorProductMap h

/-- If `f` and `f'` act as the scalars `a` and `b` on the ranges of `e` and `g`, that is
`f * e = a • e` and `f' * g = b • g`, then `f ⊗ f'` acts as `a * b` on the range of `e ⊗ g`. -/
theorem Module.End.map_mul_map_of_mul_eq_smul {f e : Module.End R M} {f' g : Module.End R N}
    {a b : R} (h₁ : f * e = a • e) (h₂ : f' * g = b • g) :
    TensorProduct.map f f' * TensorProduct.map e g = (a * b) • TensorProduct.map e g := by
  rw [← TensorProduct.map_mul, h₁, h₂, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    smul_smul]

/-- If `f` acts as the scalar `a` on the range of `e`, that is `f * e = a • e`, then `f ⊗ 1` acts
as `a` on the range of `e ⊗ g`. -/
theorem Module.End.rTensor_mul_map_of_mul_eq_smul {f e : Module.End R M} (g : Module.End R N)
    {a : R} (h : f * e = a • e) :
    f.rTensor N * TensorProduct.map e g = a • TensorProduct.map e g := by
  rw [LinearMap.rTensor_def, ← Module.End.one_eq_id, ← mul_one a]
  exact map_mul_map_of_mul_eq_smul h (by rw [one_mul, one_smul])

/-- If `f` acts as the scalar `a` on the range of `g`, that is `f * g = a • g`, then `1 ⊗ f` acts
as `a` on the range of `e ⊗ g`. -/
theorem Module.End.lTensor_mul_map_of_mul_eq_smul {f g : Module.End R N} (e : Module.End R M)
    {a : R} (h : f * g = a • g) :
    f.lTensor M * TensorProduct.map e g = a • TensorProduct.map e g := by
  rw [LinearMap.lTensor_def, ← Module.End.one_eq_id, ← one_mul a]
  exact map_mul_map_of_mul_eq_smul (by rw [one_mul, one_smul]) h
