/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.SecondKind
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Zeros of the spherical Bessel functions

The zeros of the spherical Bessel function `j_l` away from the origin are the zeros of its even
analytic factor `sphericalBesselJDivPow l`, which equals `j_l(x) / x ^ l` for `x ≠ 0` and does not
vanish at the origin. They are simple, because `j_l` and `j_{l + 1}` have no common zero there.

For `l = 1` the zeros are located. Since `x ^ 3 * sphericalBesselJDivPow 1 x = sin x - x cos x`,
they are the non-zero solutions of `tan x = x`. There is none in `[-π, π]`, and exactly one in
each interval `[n π, (n + 1) π]` with `n ≥ 1`, which lies in `(n π, n π + π / 2)`: the positive
zeros interlace the positive zeros of the sine. The smallest one, `x₁ ≈ 4.493`, lies in
`(π, 3 π / 2)`. It fixes the first diffractive minimum of a uniform sphere.

## Main statements

* `sphericalBesselJ_eq_zero_iff_of_ne_zero`: away from the origin, `j_l` and
  `sphericalBesselJDivPow l` have the same zeros.
* `deriv_sphericalBesselJDivPow_ne_zero_of_eq_zero` and
  `deriv_sphericalBesselJ_ne_zero_of_eq_zero`: these zeros are simple, for every `l`.
* `sphericalBesselJDivPow_one_eq_zero_iff`: for `l = 1` they are the solutions of `tan x = x` with
  `x ≠ 0`.
* `sphericalBesselJDivPow_one_pos_of_abs_le_pi`: there is no zero for `|x| ≤ π`.
* `mem_Ioo_of_sphericalBesselJDivPow_one_eq_zero` and
  `existsUnique_sphericalBesselJDivPow_one_eq_zero`: the interlacing with the zeros of the sine.
* `exists_isLeast_sphericalBesselJDivPow_one_eq_zero`: the smallest positive zero lies in
  `(π, 3 π / 2)`.

## References

* NIST Digital Library of Mathematical Functions, §10.21(i) and §10.58.
-/

public section

open Real Set

namespace EpsilonEridani

/-! ### Zeros away from the origin are simple -/

/-- `sphericalBesselJDivPow l` does not vanish at the origin, so its zeros are non-zero. -/
theorem ne_zero_of_sphericalBesselJDivPow_eq_zero {l : ℕ} {x : ℝ}
    (h : sphericalBesselJDivPow l x = 0) : x ≠ 0 := by
  rintro rfl
  simp [(Nat.doubleFactorial_pos _).ne'] at h

/-- `sphericalBesselJDivPow l` and `sphericalBesselJDivPow (l + 1)` have no common zero. -/
theorem sphericalBesselJDivPow_succ_ne_zero_of_eq_zero {l : ℕ} {x : ℝ}
    (h : sphericalBesselJDivPow l x = 0) : sphericalBesselJDivPow (l + 1) x ≠ 0 := by
  have hx := ne_zero_of_sphericalBesselJDivPow_eq_zero h
  intro h'
  have hw :=
    sphericalBesselJ_succ_mul_sphericalBesselY_sub_sphericalBesselJ_mul_sphericalBesselY_succ l hx
  refine pow_ne_zero 2 hx ?_
  simpa [sphericalBesselJ_def, h, h'] using hw.symm

/-- **The zeros of `sphericalBesselJDivPow l` are simple**: its derivative does not vanish where the
function does. These are the zeros of the spherical Bessel function `j_l` away from the origin; see
`deriv_sphericalBesselJ_ne_zero_of_eq_zero` for `j_l` itself. -/
theorem deriv_sphericalBesselJDivPow_ne_zero_of_eq_zero {l : ℕ} {x : ℝ}
    (h : sphericalBesselJDivPow l x = 0) : deriv (sphericalBesselJDivPow l) x ≠ 0 := by
  rw [deriv_sphericalBesselJDivPow]
  exact mul_ne_zero (neg_ne_zero.2 (ne_zero_of_sphericalBesselJDivPow_eq_zero h))
    (sphericalBesselJDivPow_succ_ne_zero_of_eq_zero h)

/-- Away from the origin, the zeros of the spherical Bessel function `j_l` are the zeros of its
even factor `sphericalBesselJDivPow l`. -/
theorem sphericalBesselJ_eq_zero_iff_of_ne_zero {l : ℕ} {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJ l x = 0 ↔ sphericalBesselJDivPow l x = 0 := by
  simp [sphericalBesselJ_def, hx]

/-- **The zeros of the spherical Bessel function `j_l` away from the origin are simple**: its
derivative does not vanish at a zero `x ≠ 0`. At the origin `j_l` has a zero of multiplicity `l`. -/
theorem deriv_sphericalBesselJ_ne_zero_of_eq_zero {l : ℕ} {x : ℝ} (hx : x ≠ 0)
    (h : sphericalBesselJ l x = 0) : deriv (sphericalBesselJ l) x ≠ 0 := by
  rw [sphericalBesselJ_eq_zero_iff_of_ne_zero hx] at h
  simp [deriv_sphericalBesselJ, h, hx, sphericalBesselJDivPow_succ_ne_zero_of_eq_zero h]

/-! ### The zeros for `l = 1` -/

/-- **The zeros of `sphericalBesselJDivPow 1`** are the non-zero solutions of `tan x = x`. -/
theorem sphericalBesselJDivPow_one_eq_zero_iff {x : ℝ} :
    sphericalBesselJDivPow 1 x = 0 ↔ x ≠ 0 ∧ tan x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Nat.doubleFactorial]
  have hzero : sphericalBesselJDivPow 1 x = 0 ↔ sin x - x * cos x = 0 := by
    rw [← pow_three_mul_sphericalBesselJDivPow_one]
    simp [hx]
  rw [hzero, sub_eq_zero]
  rcases eq_or_ne (cos x) 0 with hc | hc
  · -- Here `sin x ≠ 0`, and `tan x` has the junk value `0 ≠ x`.
    have hs : sin x ≠ 0 := fun hs => by simpa [hs, hc] using sin_sq_add_cos_sq x
    simp [tan_eq_sin_div_cos, hc, hs, hx.symm]
  · simp [tan_eq_sin_div_cos, div_eq_iff hc, hx]

/-- For `c ≥ 0`, `y ↦ sin y - (c + y) cos y` is strictly increasing on `[0, π]`: its derivative is
`(c + y) sin y`. -/
private lemma strictMonoOn_sin_sub_mul_cos {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (fun y => sin y - (c + y) * cos y) (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) fun y hy => ?_
  rw [interior_Icc] at hy
  have h : HasDerivAt (fun y => sin y - (c + y) * cos y) ((c + y) * sin y) y :=
    ((hasDerivAt_sin y).sub (((hasDerivAt_id' y).const_add c).mul (hasDerivAt_cos y))).congr_deriv
      (by ring)
  rw [h.deriv]
  exact mul_pos (add_pos_of_nonneg_of_pos hc hy.1) (sin_pos_of_mem_Ioo hy)

/-- Shifting by `n π` changes `sin x - x cos x` by the sign `(-1) ^ n` only, up to the explicit
factor `x`. -/
private lemma sphericalBesselJDivPow_one_add_nat_mul_pi_eq_zero_iff {n : ℕ} {y : ℝ}
    (hy : y + n * π ≠ 0) :
    sphericalBesselJDivPow 1 (y + n * π) = 0 ↔ sin y - (n * π + y) * cos y = 0 := by
  have h : (y + n * π) ^ 3 * sphericalBesselJDivPow 1 (y + n * π) =
      (-1) ^ n * (sin y - (n * π + y) * cos y) := by
    rw [pow_three_mul_sphericalBesselJDivPow_one, sin_add_nat_mul_pi, cos_add_nat_mul_pi]
    ring
  rw [← mul_right_inj' (pow_ne_zero 3 hy), mul_zero, h]
  simp

/-- `sphericalBesselJDivPow 1` is positive on `[-π, π]`, where it has therefore no zero. -/
theorem sphericalBesselJDivPow_one_pos_of_abs_le_pi {x : ℝ} (hx : |x| ≤ π) :
    0 < sphericalBesselJDivPow 1 x := by
  rw [← sphericalBesselJDivPow_abs]
  rcases (abs_nonneg x).eq_or_lt with h0 | h0
  · simp [← h0, Nat.doubleFactorial]
  · have h := strictMonoOn_sin_sub_mul_cos le_rfl (left_mem_Icc.2 pi_nonneg) ⟨h0.le, hx⟩ h0
    simp only [sin_zero, cos_zero, zero_add, mul_one, sub_zero] at h
    rw [sphericalBesselJDivPow_one_of_ne_zero h0.ne']
    positivity

/-- **Location of the zeros of `sphericalBesselJDivPow 1`**: a zero in `[n π, (n + 1) π]` lies in
the open first half `(n π, n π + π / 2)`. In particular `sphericalBesselJDivPow 1` does not vanish
at `n π`. -/
theorem mem_Ioo_of_sphericalBesselJDivPow_one_eq_zero {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (n * π) ((n + 1) * π)) (h : sphericalBesselJDivPow 1 x = 0) :
    x ∈ Ioo (n * π) (n * π + π / 2) := by
  have hn : (0 : ℝ) ≤ n * π := by positivity
  have hx0 := ne_zero_of_sphericalBesselJDivPow_eq_zero h
  obtain ⟨y, rfl⟩ : ∃ y, x = y + n * π := ⟨x - n * π, by ring⟩
  rw [sphericalBesselJDivPow_one_add_nat_mul_pi_eq_zero_iff hx0] at h
  have hy : y ∈ Icc 0 π := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hπ : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at h hx0
    grind
  have hlt : y < π / 2 := by
    refine ((strictMonoOn_sin_sub_mul_cos hn).lt_iff_lt hy hπ).1 ?_
    simp [h]
  exact ⟨by linarith [hy.1.lt_of_ne' hy0], by linarith⟩

/-- **The positive zeros of `sphericalBesselJDivPow 1` interlace those of the sine**: for `n ≥ 1`
there is exactly one between the consecutive zeros `n π` and `(n + 1) π` of the sine. -/
theorem existsUnique_sphericalBesselJDivPow_one_eq_zero {n : ℕ} (hn : n ≠ 0) :
    ∃! x, x ∈ Icc (n * π) ((n + 1) * π) ∧ sphericalBesselJDivPow 1 x = 0 := by
  have hc : (0 : ℝ) < n * π := by positivity
  have hmono := strictMonoOn_sin_sub_mul_cos hc.le
  have hcont : ContinuousOn (fun y => sin y - (n * π + y) * cos y) (Icc 0 (π / 2)) := by fun_prop
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo (by positivity) hcont
    (show (0 : ℝ) ∈ Ioo _ _ by simp [hc])
  have hzero {z : ℝ} (hz : 0 ≤ z) := sphericalBesselJDivPow_one_add_nat_mul_pi_eq_zero_iff
    (n := n) (y := z) (by positivity)
  refine ⟨y + n * π, ⟨⟨by linarith [hy.1], by linarith [hy.2, pi_pos]⟩, (hzero hy.1.le).2 hy0⟩, ?_⟩
  rintro x ⟨hx, hx0⟩
  obtain ⟨z, rfl⟩ : ∃ z, x = z + n * π := ⟨x - n * π, by ring⟩
  have hz : z ∈ Icc 0 π := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hyπ : y ∈ Icc 0 π := ⟨hy.1.le, by linarith [hy.2, pi_pos]⟩
  rw [hmono.injOn hz hyπ (((hzero hz.1).1 hx0).trans hy0.symm)]

/-- **The first positive zero of `sphericalBesselJDivPow 1`**: its zeros on the positive
half-line have a least element, and it lies in `(π, 3 π / 2)`. -/
theorem exists_isLeast_sphericalBesselJDivPow_one_eq_zero :
    ∃ x₁ ∈ Ioo π (3 * π / 2), IsLeast {x | 0 < x ∧ sphericalBesselJDivPow 1 x = 0} x₁ := by
  obtain ⟨x₁, ⟨hx₁, h₁⟩, huniq⟩ := existsUnique_sphericalBesselJDivPow_one_eq_zero one_ne_zero
  have hloc := mem_Ioo_of_sphericalBesselJDivPow_one_eq_zero hx₁ h₁
  simp only [Nat.cast_one, one_mul] at hloc hx₁ huniq
  refine ⟨x₁, ⟨hloc.1, by linarith [hloc.2]⟩, ⟨pi_pos.trans hloc.1, h₁⟩, ?_⟩
  rintro x ⟨hx, h⟩
  by_contra! hlt
  have hπx : π < x := by
    by_contra! hle
    exact (sphericalBesselJDivPow_one_pos_of_abs_le_pi
      (abs_le.2 ⟨by linarith [pi_pos], hle⟩)).ne' h
  exact hlt.ne (huniq x ⟨⟨hπx.le, hlt.le.trans hx₁.2⟩, h⟩)

end EpsilonEridani
