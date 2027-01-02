/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Logic.Function.Extend
public import Mathlib.Algebra.GroupWithZero.Action.Pi

/-!
# Scalar multiples and positivity of extensions

Extension by zero along a map, `Function.extend f · 0`, commutes with scalar multiplication.

A function on a subset `s` extends to the whole type by `Function.extend Subtype.val`, for instance
by zero. If the function is positive, the extension is positive at the points of `s`, whatever the
values outside `s` are.
-/

public section

namespace Function

/-- Extension by zero commutes with scalar multiplication. -/
theorem extend_smul_zero {ι α β M : Type*} [Zero β] [SMulZeroClass M β] (r : M) (f : ι → α)
    (g : ι → β) : extend f (r • g) 0 = r • extend f g 0 := by
  rw [← extend_smul, smul_zero]

/-- The extension of a positive function on a subset is positive at every point of the subset. -/
theorem extend_subtypeVal_pos {α R : Type*} [Zero R] [LT R] {s : Set α} {f : s → R} {e : α → R}
    (hf : ∀ a, 0 < f a) (a : α) (ha : a ∈ s) : 0 < extend Subtype.val f e a := by
  rw [Subtype.val_injective.extend_apply f e ⟨a, ha⟩]
  exact hf ⟨a, ha⟩

end Function
