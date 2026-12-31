/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The one-parameter group of characters attached to an additive map

For an additive map `w : ι →+ 𝔸` into a commutative Banach algebra, `i ↦ exp (t * w i)` is an
additive character of `ι` for every `t : 𝔸`, and it depends multiplicatively on `t`.

## Main definitions

* `AddMonoidHom.expAddChar`: the additive character `t ↦ (i ↦ exp (t * w i))` of `𝔸` with values in
  the additive characters of `ι`.
-/

public section

namespace AddMonoidHom

variable {ι 𝔸 : Type*} [AddMonoid ι] [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- The one-parameter group `t ↦ (i ↦ exp (t * w i))` of additive characters of `ι` attached to an
additive map `w`. -/
noncomputable def expAddChar (w : ι →+ 𝔸) : AddChar 𝔸 (AddChar ι 𝔸) where
  toFun t :=
    { toFun := fun i => NormedSpace.exp (t * w i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun i j => by rw [map_add, mul_add, NormedSpace.exp_add] }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' s t := by ext; simp [add_mul, NormedSpace.exp_add]

@[simp]
theorem expAddChar_apply (w : ι →+ 𝔸) (t : 𝔸) (i : ι) :
    w.expAddChar t i = NormedSpace.exp (t * w i) :=
  (rfl)

end AddMonoidHom
