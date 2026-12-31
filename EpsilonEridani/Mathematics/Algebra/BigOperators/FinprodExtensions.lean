/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Finite products over subsets

Continues `Mathlib.Algebra.BigOperators.Finprod`. The product over a subset `s` of `t` may be taken
over the elements of the subtype `t` that lie in `s` (`finprod_subtype_mem_eq_finprod_mem`). In a
commutative group with zero, the product of a nonvanishing function over a finite set, divided by
its product over a subset, is the product over the complement of the subset
(`finprod_mem_mul_finprod_mem_inv`).
-/

public section

variable {ι : Type*}

/-- For `s ⊆ t`, the product over the elements of the subtype `t` that lie in `s` is the product
over `s`. -/
@[to_additive /-- For `s ⊆ t`, the sum over the elements of the subtype `t` that lie in `s` is the
sum over `s`. -/]
theorem finprod_subtype_mem_eq_finprod_mem {N : Type*} [CommMonoid N] {s t : Set ι} (hst : s ⊆ t)
    (f : ι → N) : ∏ᶠ (i : t) (_ : i.val ∈ s), f i = ∏ᶠ i ∈ s, f i := by
  conv_rhs => rw [← Subtype.coe_image_of_subset hst,
    finprod_mem_image Subtype.val_injective.injOn]
  simp only [Set.mem_ofPred_eq]

variable {K : Type*} [CommGroupWithZero K]

/-- The product over a finite set times the product of the inverses over a subset is the product
over the complement of the subset, for a function that does not vanish on the subset. -/
theorem finprod_mem_mul_finprod_mem_inv {s t : Set ι} (hst : s ⊆ t) (ht : t.Finite) {f : ι → K}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ᶠ i ∈ t, f i) * ∏ᶠ i ∈ s, (f i)⁻¹ = ∏ᶠ i ∈ t \ s, f i := by
  have hs := ht.subset hst
  have h0 : ∏ᶠ i ∈ s, f i ≠ 0 := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hs]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (by simpa using hi)
  rw [finprod_mem_inv_distrib _ hs, ← finprod_mem_mul_sdiff hst ht, mul_right_comm,
    mul_inv_cancel₀ h0, one_mul]
