/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential as an additive character

The exponential of a commutative Banach algebra `𝔸` turns sums into products, so it is an additive
character of `𝔸`. For an additive map `w : ι →+ 𝔸`, composing it with multiplication by `t : 𝔸` and
with `w` gives the additive character `i ↦ exp (t * w i)` of `ι`, which depends multiplicatively
on `t`.

## Main definitions

* `NormedSpace.expAddChar`: the exponential as an additive character of `𝔸`.
* `AddMonoidHom.expAddChar`: the additive character `t ↦ (i ↦ exp (t * w i))` of `𝔸` with values in
  the additive characters of `ι`.
-/

public section

variable {ι 𝔸 : Type*} [AddMonoid ι] [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

variable (𝔸) in
/-- The exponential of a commutative Banach algebra, as an additive character. -/
noncomputable def NormedSpace.expAddChar : AddChar 𝔸 𝔸 where
  toFun := NormedSpace.exp
  map_zero_eq_one' := NormedSpace.exp_zero
  map_add_eq_mul' _ _ := NormedSpace.exp_add

/-- The values of `NormedSpace.expAddChar` are those of the exponential. -/
@[simp]
theorem NormedSpace.expAddChar_apply (x : 𝔸) : NormedSpace.expAddChar 𝔸 x = NormedSpace.exp x :=
  (rfl)

namespace AddMonoidHom

/-- The one-parameter group `t ↦ (i ↦ exp (t * w i))` of additive characters of `ι` attached to an
additive map `w`. -/
noncomputable def expAddChar (w : ι →+ 𝔸) : AddChar 𝔸 (AddChar ι 𝔸) where
  toFun t := ((NormedSpace.expAddChar 𝔸).mulShift t).compAddMonoidHom w
  map_zero_eq_one' := by rw [AddChar.mulShift_zero]; ext; simp
  map_add_eq_mul' s t := by rw [← AddChar.mulShift_mul]; ext; simp

/-- The value of `w.expAddChar t` at `i` is `exp (t * w i)`. -/
@[simp]
theorem expAddChar_apply (w : ι →+ 𝔸) (t : 𝔸) (i : ι) :
    w.expAddChar t i = NormedSpace.exp (t * w i) := by
  simp [expAddChar]

end AddMonoidHom
