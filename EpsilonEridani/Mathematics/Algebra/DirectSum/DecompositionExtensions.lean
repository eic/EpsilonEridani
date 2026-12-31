/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Algebra.Hom

/-!
# Extensionality of algebra maps on homogeneous elements

The analogue for algebra maps of Mathlib's `DirectSum.decompose_lhom_ext`.

## Main statements

* `DirectSum.decompose_algHom_ext`: algebra maps that agree on homogeneous elements are equal.
-/

public section

/-- Two algebra maps out of an algebra with a decomposition are equal if they agree on homogeneous
elements. -/
theorem DirectSum.decompose_algHom_ext {R A B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [DecidableEq ι] (𝒜 : ι → Submodule R A) [Decomposition 𝒜]
    {f g : A →ₐ[R] B} (h : ∀ i, ∀ x ∈ 𝒜 i, f x = g x) : f = g :=
  AlgHom.toLinearMap_injective <|
    decompose_lhom_ext 𝒜 fun i => LinearMap.ext fun x => h i x x.property
