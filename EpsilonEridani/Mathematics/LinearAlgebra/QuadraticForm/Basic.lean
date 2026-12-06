/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The polar bilinear map on the diagonal

This file extends `Mathlib.LinearAlgebra.QuadraticForm.Basic` with the diagonal of
`QuadraticMap.polarBilin` as a scalar multiple over the ring of scalars. Mathlib's
`QuadraticMap.polar_self` states it with a natural-number multiple, which does not combine with
the scalar actions of the ring.

## Main results

- `QuadraticMap.polarBilin_self`: `Q.polarBilin x x = (2 : R) • Q x`.
-/

public section

namespace QuadraticMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- On the diagonal the polar bilinear map of a quadratic map is twice the map, as a multiple
by the scalar `2 : R`. -/
theorem polarBilin_self (Q : QuadraticMap R M N) (x : M) : Q.polarBilin x x = (2 : R) • Q x := by
  rw [polarBilin_apply_apply, polar_self, two_nsmul, two_smul]

end QuadraticMap
