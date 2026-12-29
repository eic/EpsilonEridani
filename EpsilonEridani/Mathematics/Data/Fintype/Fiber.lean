/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Data.Fintype.Fiber

/-!
# Equivalences of finite families with equal multisets of values
-/

public section

namespace EpsilonEridani.Function

/-- A chosen equivalence reindexing two finite families with the same multiset of values. -/
noncomputable def equivOfMapUnivEq {A B C : Type*} [Fintype A] [Fintype B]
    {a : A → C} {b : B → C} (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    {e : A ≃ B // ∀ x, b (e x) = a x} :=
  let he := _root_.Function.exists_equiv_of_map_univ_eq h
  ⟨he.choose, congrFun he.choose_spec⟩

end EpsilonEridani.Function
