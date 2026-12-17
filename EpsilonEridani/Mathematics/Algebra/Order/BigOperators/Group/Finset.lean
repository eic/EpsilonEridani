/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import EpsilonEridani.Mathematics.Algebra.Order.Group.PosPart

/-!
# Sums of negative parts

The sum of the negative parts of a finite family is at most the sum of its absolute values
(`Finset.sum_negPart_le_sum_abs`), the companion of Mathlib's `Finset.abs_sum_le_sum_abs`. For a
family of signed weights it bounds the absolute weight carried by the negative members by the total
absolute weight.
-/

public section

namespace Finset

variable {ι G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- The sum of the negative parts of a finite family is at most the sum of its absolute
values. -/
theorem sum_negPart_le_sum_abs (f : ι → G) (s : Finset ι) :
    ∑ i ∈ s, (f i)⁻ ≤ ∑ i ∈ s, |f i| :=
  sum_le_sum fun i _ => negPart_le_abs (f i)

end Finset
