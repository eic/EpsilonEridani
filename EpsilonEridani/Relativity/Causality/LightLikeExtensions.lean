/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Causality.LightLike
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions

/-!
# Extensions to Physlib's light-like vectors

A light-like vector is a limit of spacelike ones: shrinking the time component of a nonzero
light-like vector by any factor strictly between `0` and `2` gives a spacelike vector. This
complements Physlib's `Physlib.Relativity.Causality.LightLike`.

## Main results

* `Lorentz.Vector.timeComponent_ne_zero_of_lightLike`: a nonzero light-like vector has nonzero
  time component.
* `Lorentz.Vector.causalCharacter_sub_ofTemporalComponent_eq_spaceLike_of_lightLike`: for a
  nonzero light-like `v` and `0 < t < 2`, the vector `v - t v⁰ e₀` is spacelike.
-/

public section

namespace Lorentz
namespace Vector

variable {d : ℕ}

/-- A nonzero light-like vector has nonzero time component. -/
lemma timeComponent_ne_zero_of_lightLike {v : Vector d}
    (hv : causalCharacter v = CausalCharacter.lightLike) (hne : v ≠ 0) :
    v.timeComponent ≠ 0 := by
  intro h0
  rw [lightLike_iff_norm_sq_zero, minkowskiProduct_self_eq_sq_sub, h0] at hv
  have hs : ‖v.spatialPart‖ = 0 := by nlinarith [norm_nonneg v.spatialPart]
  exact hne (eq_zero_of_timeComponent_of_spatialPart h0 (norm_eq_zero.1 hs))

/-- Shrinking the time component of a nonzero light-like vector `v` by a factor `1 - t` with
`0 < t < 2` gives a spacelike vector: `v - t v⁰ e₀` is spacelike. -/
lemma causalCharacter_sub_ofTemporalComponent_eq_spaceLike_of_lightLike {v : Vector d}
    (hv : causalCharacter v = CausalCharacter.lightLike) (hne : v ≠ 0) {t : ℝ} (ht₀ : 0 < t)
    (ht₂ : t < 2) :
    causalCharacter (v - ofTemporalComponent (t * v.timeComponent)) =
      CausalCharacter.spaceLike := by
  have h0 := timeComponent_ne_zero_of_lightLike hv hne
  rw [lightLike_iff_norm_sq_zero, minkowskiProduct_self_eq_sq_sub] at hv
  have ht : (v - ofTemporalComponent (t * v.timeComponent)).timeComponent =
      (1 - t) * v.timeComponent := by
    simp only [apply_sub, timeComponent_ofTemporalComponent]
    ring
  rw [spaceLike_iff_norm_sq_neg, minkowskiProduct_self_eq_sq_sub,
    spatialPart_sub_ofTemporalComponent, ht]
  have hsq : 0 < v.timeComponent ^ 2 := by positivity
  nlinarith [mul_pos ht₀ (sub_pos.2 ht₂)]

end Vector
end Lorentz
