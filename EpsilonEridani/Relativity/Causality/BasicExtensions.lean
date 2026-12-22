/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Causality.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Extensions of the causal character of Lorentz vectors

Facts about `Physlib`'s causal character `Lorentz.Vector.causalCharacter` that go beyond
`Physlib`'s own API: the spatial part of a spacelike vector does not vanish
(`spatialPart_ne_zero_of_spaceLike`), a nonzero vector with vanishing time component is
spacelike (`causalCharacter_eq_spaceLike_of_timeComponent_eq_zero`), so a nonzero vector that is
not spacelike has nonzero time component (`timeComponent_ne_zero_of_ne_spaceLike`), and the
equal-time
projection `v - ofTemporalComponent v.timeComponent` of a vector with nonzero spatial part is
spacelike
(`causalCharacter_sub_ofTemporalComponent_timeComponent_eq_spaceLike_of_spatialPart_ne_zero`).
Every spacelike vector also has a future-timelike Minkowski-orthogonal vector
(`exists_future_timeLike_orthogonal_of_spaceLike`).
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

/-- The spatial part of a spacelike vector does not vanish: a spacelike vector is never purely
temporal. -/
lemma spatialPart_ne_zero_of_spaceLike {d : ℕ} (v : Vector d)
    (hv : causalCharacter v = CausalCharacter.spaceLike) : spatialPart v ≠ 0 := by
  intro h
  have h' : ⟪v, v⟫ₘ < 0 := (spaceLike_iff_norm_sq_neg v).mp hv
  rw [minkowskiProduct_self_eq_sq_sub, h, norm_zero] at h'
  nlinarith [sq_nonneg v.timeComponent]

/-- A nonzero Lorentz vector with vanishing time component is spacelike. -/
lemma causalCharacter_eq_spaceLike_of_timeComponent_eq_zero {d : ℕ} {v : Vector d}
    (h0 : v.timeComponent = 0) (hne : v ≠ 0) :
    causalCharacter v = CausalCharacter.spaceLike := by
  have hsp : spatialPart v ≠ 0 := fun h =>
    hne (eq_zero_of_timeComponent_of_spatialPart h0 h)
  refine (spaceLike_iff_norm_sq_neg v).mpr ?_
  rw [minkowskiProduct_self_eq_sq_sub, h0, zero_pow two_ne_zero, zero_sub, neg_lt_zero]
  exact pow_pos (norm_pos_iff.mpr hsp) 2

/-- A nonzero Lorentz vector that is not spacelike has nonzero time component. -/
lemma timeComponent_ne_zero_of_ne_spaceLike {d : ℕ} {v : Vector d}
    (hv : causalCharacter v ≠ CausalCharacter.spaceLike) (hne : v ≠ 0) :
    v.timeComponent ≠ 0 :=
  fun h0 => hv (causalCharacter_eq_spaceLike_of_timeComponent_eq_zero h0 hne)

/-- The equal-time projection `v - v⁰ e₀` of a vector with nonzero spatial part is spacelike. -/
lemma causalCharacter_sub_ofTemporalComponent_timeComponent_eq_spaceLike_of_spatialPart_ne_zero
    {d : ℕ} (v : Vector d) (hv : spatialPart v ≠ 0) :
    causalCharacter (v - ofTemporalComponent v.timeComponent) = CausalCharacter.spaceLike :=
  causalCharacter_eq_spaceLike_of_timeComponent_eq_zero
    (timeComponent_sub_ofTemporalComponent_timeComponent v)
    (fun h => hv (by rw [← spatialPart_sub_ofTemporalComponent v v.timeComponent, h]; ext i; simp))

/-- Every spacelike vector is Minkowski-orthogonal to a future-timelike vector. -/
lemma exists_future_timeLike_orthogonal_of_spaceLike {d : ℕ} (v : Vector d)
    (hv : causalCharacter v = .spaceLike) :
    ∃ u : Vector d, 0 < ⟪u, u⟫ₘ ∧ 0 < u.timeComponent ∧ ⟪u, v⟫ₘ = 0 := by
  let u := ofTimeAndSpatial (‖v.spatialPart‖ ^ 2) (v.timeComponent • v.spatialPart)
  have hvs : v.timeComponent ^ 2 < ‖v.spatialPart‖ ^ 2 := by
    have h := (spaceLike_iff_norm_sq_neg v).1 hv
    rw [minkowskiProduct_self_eq_sq_sub] at h
    linarith
  have hsp : 0 < ‖v.spatialPart‖ ^ 2 := (sq_nonneg v.timeComponent).trans_lt hvs
  have hu0 : 0 < u.timeComponent := by
    simpa only [u, timeComponent_ofTimeAndSpatial_eq] using hsp
  have hu : 0 < ⟪u, u⟫ₘ := by
    simp only [u, minkowskiProduct_ofTimeAndSpatial_eq, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [mul_pos hsp (sub_pos.mpr hvs)]
  have huv : ⟪u, v⟫ₘ = 0 := by
    rw [← ofTimeAndSpatial_timeComponent_spatialPart_eq v]
    simp only [u, minkowskiProduct_ofTimeAndSpatial_eq, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  exact ⟨u, hu, hu0, huv⟩

end Vector
end Lorentz
