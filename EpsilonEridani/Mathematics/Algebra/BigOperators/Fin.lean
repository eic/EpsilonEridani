/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.DataStructures.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Products of lists of functions on `Fin n` in a group

The inverse of the product of a list `List.ofFn f` in a (not necessarily commutative) group is the
product of the inverses in reversed order. This rests on the structure-free fact that reindexing
`List.ofFn f` by `Fin.rev` reverses the list, `List.ofFn_rev`, which lives in its algebra-free
home `EpsilonEridani.Mathematics.DataStructures.List.OfFn`.

The identity is needed for traced products of Wilson lines. It identifies the product of the
inverses at reversed indices with the inverse of the product, which for unitary factors is its
Hermitian conjugate, and gives the invariance of the Wilson-line correlators under reversal of the
order of the arguments.

## Main results

- `List.prod_ofFn_inv_rev`: the product of the `(f i.rev)⁻¹` is the inverse of the product of
  the `f i`.
-/

public section

namespace List

/-- The inverse of a product in a group is the product of the inverses in reversed order,
stated for the list `List.ofFn f`. -/
lemma prod_ofFn_inv_rev {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) :
    (List.ofFn fun i => (f i.rev)⁻¹).prod = (List.ofFn f).prod⁻¹ := by
  rw [List.prod_inv_reverse, List.map_ofFn, ← List.ofFn_rev, Function.comp_def]

end List
