/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# `finSumFinEquiv` on `Fin 4 ≃ Fin 1 ⊕ Fin 3`

The values of `finSumFinEquiv.symm : Fin 4 → Fin 1 ⊕ Fin 3`, written out in vector notation
(`finSumFinEquiv_symm_fin_one_fin_three_eq_cons`): `0` goes to the left summand and `1, 2, 3` to
the right summand. This is the index split of four-dimensional Minkowski space into a time index
and three spatial indices.
-/

public section

/-- The values of `finSumFinEquiv.symm : Fin 4 → Fin 1 ⊕ Fin 3`: `0 ↦ Sum.inl 0` and
`k + 1 ↦ Sum.inr k`. -/
theorem finSumFinEquiv_symm_fin_one_fin_three_eq_cons :
    ⇑(finSumFinEquiv (m := 1) (n := 3)).symm =
      ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] := by
  ext i
  fin_cases i <;> rfl
