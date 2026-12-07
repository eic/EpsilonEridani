/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.List.OfFn

/-!
# Reversal of a list built from a function on `Fin n`

`List.ofFn` turns a function on `Fin n` into the list of its values in index order; reindexing
the function by `Fin.rev` before building the list reverses that order.

This is the structure-free fact behind identities that compare an expression indexed by
`i.rev` with the corresponding expression in reversed order: it turns the reindexed list into
the reversed one, so that identities about products over such lists, such as the group identity
`List.prod_ofFn_inv_rev` of `EpsilonEridani.Mathematics.Algebra.BigOperators.Fin`, reduce to
the standard lemmas about `List.reverse`.

## Main results

- `List.ofFn_rev`: reindexing `List.ofFn f` by `Fin.rev` reverses the list.
-/

public section

namespace List

/-- Reindexing `List.ofFn` by `Fin.rev` reverses the list. -/
lemma ofFn_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega

end List
