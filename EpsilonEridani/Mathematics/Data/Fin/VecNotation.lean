/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Fin.VecNotation

/-!
# `Matrix.vecCons` and `Function.update`

Facts relating the vector notation `Matrix.vecCons` (and `![a, b]`) to `Function.update`.
They let a statement about updating one entry of a family, such as the multilinearity lemmas
`MultilinearMap.map_update_add` and `MultilinearMap.map_update_smul`, be applied to a family
written in vector notation.

## Main results

- `Matrix.vecCons_update`: an update of the tail moves out through `vecCons`, as
  `Fin.cons_update` does for `Fin.cons`.
- `Matrix.vecCons_pair_eq_update`: a pair with a replaced second entry is an update of the
  original pair.
- `EpsilonEridani.vecCons_pair_eq_update_zero`: the corresponding update of the first entry.
-/

public section

namespace Matrix

variable {α : Type*}

/-- An update of the tail moves out through `vecCons`: `Fin.cons_update` for
`Matrix.vecCons`. -/
theorem vecCons_update {n : ℕ} (x : α) (p : Fin n → α) (i : Fin n) (y : α) :
    vecCons x (Function.update p i y) = Function.update (vecCons x p) i.succ y :=
  Fin.cons_update (α := fun _ => α) x p i y

/-- A pair with a replaced second entry is an update of the original pair. -/
theorem vecCons_pair_eq_update (a b x : α) : ![a, x] = Function.update ![a, b] 1 x := by
  rw [← Fin.succ_zero_eq_one, ← vecCons_update]
  exact congrArg (vecCons a) (Fin.update_cons_zero (α := fun _ => α) b ![] x).symm

end Matrix

namespace EpsilonEridani

/-- A pair with a replaced first entry is an update of the original pair. -/
theorem vecCons_pair_eq_update_zero {α : Type*} (a b x : α) :
    ![x, b] = Function.update ![a, b] 0 x :=
  (Fin.update_cons_zero (α := fun _ => α) a ![b] x).symm

end EpsilonEridani
