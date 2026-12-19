/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Evaluation of top-degree alternating forms

A top-degree form is nonzero exactly when it is nonzero on any reindexing of a basis.
This allows one to detect nonzero forms using basis vectors in a convenient order.
-/

public section

namespace EpsilonEridani.AlternatingMap

open Module

/-- A top-degree alternating form is nonzero on a bijective reindexing of a basis
if and only if the form is nonzero. -/
theorem map_basis_comp_ne_zero_iff {R M ι κ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite κ] (f : M [⋀^κ]→ₗ[R] R) (b : Basis ι R M)
    {p : κ → ι} (hp : Function.Bijective p) : f (b ∘ p) ≠ 0 ↔ f ≠ 0 := by
  simpa only [Basis.coe_reindex, Equiv.symm_symm, Equiv.coe_ofBijective] using
    f.map_basis_ne_zero_iff (b.reindex (Equiv.ofBijective p hp).symm)

end EpsilonEridani.AlternatingMap
