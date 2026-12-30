/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Splitting two factors off a product over a finite type

Continues `Mathlib.Algebra.BigOperators.Group.Finset.Basic`. A product over a finite type is the
product of its factors at two distinct indices `a ≠ b` times the product over the complement of
`{a, b}` (`Fintype.prod_eq_mul_mul_prod_compl`), the two-index analogue of
`Fintype.prod_eq_mul_prod_compl`; additively, a sum is its two terms at `a` and `b` plus the sum
over the other indices (`Fintype.sum_eq_add_add_sum_compl`).
-/

public section

namespace Fintype

open Finset

variable {ι M : Type*} [CommMonoid M] [Fintype ι] [DecidableEq ι]

/-- A product over a finite type is its factors at two distinct indices `a ≠ b` times the product
over the complement of `{a, b}`. -/
@[to_additive /-- A sum over a finite type is its terms at two distinct indices `a ≠ b` plus the
sum over the complement of `{a, b}`. -/]
theorem prod_eq_mul_mul_prod_compl {a b : ι} (h : a ≠ b) (f : ι → M) :
    ∏ i, f i = f a * f b * ∏ i ∈ ({a, b} : Finset ι)ᶜ, f i := by
  rw [← prod_mul_prod_compl {a, b} f, prod_pair h]

end Fintype
