/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# The algebra map underlying a bialgebra equivalence

A bialgebra equivalence has an underlying algebra map in two ways, through the underlying algebra
equivalence and through the underlying bialgebra map. They agree, and the second is taken as the
normal form, in line with Mathlib's `BialgEquiv.toCoalgEquiv_toCoalgHom`.

## Main statements

* `BialgEquiv.toAlgEquiv_toAlgHom`: the two algebra maps agree.
-/

public section

/-- The algebra map underlying the algebra equivalence of a bialgebra equivalence is the one
underlying its bialgebra map. -/
@[simp]
theorem BialgEquiv.toAlgEquiv_toAlgHom {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [CoalgebraStruct R A] [CoalgebraStruct R B] (e : A ≃ₐc[R] B) :
    e.toAlgEquiv.toAlgHom = e.toBialgHom.toAlgHom :=
  rfl
