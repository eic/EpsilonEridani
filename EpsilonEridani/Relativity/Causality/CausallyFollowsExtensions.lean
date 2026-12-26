/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Causality.CausallyFollows

/-!
# Extensions of the causal and chronological future of the origin

A vector in the causal future of the origin with positive Minkowski square has positive time
component (`timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos`):
`causallyFollows_zero_iff` gives `0 ≤ y⁰`, and a time-like vector has `y⁰ ≠ 0`
(`time_component_ne_zero_of_timelike`). It is what keeps the energy of an on-shell momentum of
positive mass positive under an orthochronous Lorentz transformation.

The chronological future `interiorFutureLightCone 0` of the origin consists of the vectors of
positive Minkowski square and positive time component (`mem_interiorFutureLightCone_zero_iff`), the
companion of Physlib's `causallyFollows_zero_iff`.

## References

* PhyslibFrontier's `Lorentz.Vector.mem_interiorFutureLightCone_iff` is the same characterisation
  for the chronological future of an arbitrary event.
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

/-- A vector is in the chronological future of the origin exactly when it is time-like,
`0 < ⟪y, y⟫ₘ`, with positive time component. -/
lemma mem_interiorFutureLightCone_zero_iff {d : ℕ} {y : Vector d} :
    y ∈ interiorFutureLightCone 0 ↔ 0 < ⟪y, y⟫ₘ ∧ 0 < y.timeComponent := by
  rw [interiorFutureLightCone, Set.mem_ofPred_eq, sub_zero, timeLike_iff_norm_sq_pos]

/-- A vector in the causal future of the origin with positive Minkowski square, `0 < ⟪y, y⟫ₘ`,
has positive time component. -/
lemma timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos {d : ℕ} {y : Vector d}
    (h : causallyFollows 0 y) (hy : 0 < ⟪y, y⟫ₘ) : 0 < y.timeComponent :=
  (causallyFollows_zero_iff.mp h).2.lt_of_ne'
    (time_component_ne_zero_of_timelike ((timeLike_iff_norm_sq_pos y).mpr hy))

end Vector
end Lorentz
