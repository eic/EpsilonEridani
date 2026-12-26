/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of an element shifted by a multiple of the unit

In a real Banach algebra the shift of `b` by `-κ` damps the exponential `exp (t b)` by the factor
`exp (-t κ)`. If `κ` is at least `‖b‖`, the exponentials `exp (t (b - κ))`, `t ≥ 0`, are therefore
contractions. This is the norm estimate for a balance of a gain `b` and a loss at the rate `κ`.

## Main results

* `NormedSpace.norm_exp_smul_sub_smul_one_le`: `‖exp (t (b - κ))‖ ≤ exp (t (‖b‖ - κ))` for `t ≥ 0`.
-/

public section

namespace NormedSpace

/-- For `t ≥ 0` the exponential of `t (b - κ)` has norm at most `exp (t (‖b‖ - κ))`. In particular
it is a contraction if `‖b‖ ≤ κ`. -/
theorem norm_exp_smul_sub_smul_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (h_one : ‖(1 : A)‖ ≤ 1) (b : A) (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • (b - κ • (1 : A)))‖ ≤ Real.exp (t * (‖b‖ - κ)) := by
  have h : t • (b - κ • (1 : A)) = t • b + (-(t * κ)) • (1 : A) := by module
  rw [h, exp_add_real_smul_one, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    show t * (‖b‖ - κ) = -(t * κ) + ‖b‖ * t by ring, Real.exp_add]
  gcongr
  simpa only [Real.norm_of_nonneg ht] using TauCeti.norm_exp_smul_le h_one b t

end NormedSpace
