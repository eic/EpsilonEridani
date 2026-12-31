/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Basic
public import EpsilonEridani.SpaceAndTime.Space.SliceExtensions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The volume of a closed ball in `Space`, and the plane integral of a half-chord

Extensions to `Physlib.SpaceAndTime.Space.Integrals.Basic`, which evaluates the volume of the
unit ball of `Space`. Scaling it, the closed ball of radius `R ≥ 0` about any point of `Space`
has volume `4/3 π R³`; scaling the area of the unit disc in `Space 2`, which that module also
evaluates, the closed disc of radius `R ≥ 0` has area `π R²`. With that unit area, polar
coordinates on the plane (Mathlib's `integral_fun_norm_addHaar`) integrate the powers of the
half-chord `√(R² - ‖b‖²)` of the ball of radius `R` over the plane.

## Main statements

* `Space.integrable_indicator_closedBall_slice_symm`: a constant restricted to a chord is
  integrable for measures finite on compact sets.
* `Space.integral_indicator_closedBall_slice_symm`: integrates a constant along the chord
  with respect to Lebesgue measure for `R ≥ 0`.
* `Space.volume_real_closedBall_three`: `volume.real (closedBall x R) = 4 / 3 * π * R ^ 3`.
* `Space.volume_real_closedBall_two`: `volume.real (closedBall x R) = π * R ^ 2` in `Space 2`.
* `Space.integral_sqrt_sq_sub_norm_sq_pow`: in polar coordinates on `Space 2`,
  `∫ √(R² - ‖b‖²)^(m+1) d²b = 2π R^(m+3) / (m + 3)`.
-/

public section

open MeasureTheory Metric Real Set

namespace Space

/-- A constant restricted to the part of a coordinate line inside a closed ball is integrable
for any measure finite on compact sets. -/
@[fun_prop]
lemma integrable_indicator_closedBall_slice_symm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] {d : ℕ}
    (i : Fin d.succ) (R : ℝ) (b : Space d) (c : E) :
    Integrable (fun z : ℝ => (Metric.closedBall 0 R).indicator (fun _ => c)
      ((slice i).symm (z, b))) μ := by
  rcases le_or_gt ‖b‖ R with hb | hb
  · rw [indicator_closedBall_slice_symm i hb]
    exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  · simp [slice_symm_notMem_closedBall i hb]

/-- For `R ≥ 0`, the Lebesgue integral of a constant on the part of a coordinate line inside
the closed ball of radius `R` is the constant scaled by the chord length. For a line that misses
the ball, the integral is zero. -/
@[simp]
lemma integral_indicator_closedBall_slice_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : ℕ} (i : Fin d.succ) {R : ℝ}
    (hR : 0 ≤ R) (b : Space d) (c : E) :
    (∫ z : ℝ, (Metric.closedBall 0 R).indicator (fun _ => c) ((slice i).symm (z, b))) =
      (2 * √(R ^ 2 - ‖b‖ ^ 2)) • c := by
  rcases le_or_gt ‖b‖ R with hb | hb
  · have hs : -√(R ^ 2 - ‖b‖ ^ 2) ≤ √(R ^ 2 - ‖b‖ ^ 2) := by
      linarith [sqrt_nonneg (R ^ 2 - ‖b‖ ^ 2)]
    rw [indicator_closedBall_slice_symm i hb, integral_indicator_const _ measurableSet_Icc,
      volume_real_Icc_of_le hs, sub_neg_eq_add, ← two_mul]
  · have hneg : R ^ 2 - ‖b‖ ^ 2 ≤ 0 := by nlinarith
    simp [slice_symm_notMem_closedBall i hb, sqrt_eq_zero'.2 hneg]

/-- The closed ball of radius `R ≥ 0` about any point of `Space` has volume `4/3 π R³`. -/
@[simp]
lemma volume_real_closedBall_three (x : Space) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall x R) = 4 / 3 * π * R ^ 3 := by
  simp [Measure.addHaar_real_closedBall _ _ hR, finrank_eq_dim, volume_metricBall_three_real]
  ring

/-- The closed disc of radius `R ≥ 0` about any point of `Space 2` has area `π R²`. -/
@[simp]
lemma volume_real_closedBall_two (x : Space 2) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall x R) = π * R ^ 2 := by
  simp [Measure.addHaar_real_closedBall _ _ hR, finrank_eq_dim, volume_metricBall_two_real]
  ring

/-- The inverse fourth power of the norm is integrable outside a positive-radius disc.
This is the planar specialization of TauCeti's radial tail integrability criterion. -/
lemma integrableOn_inv_norm_pow_four_compl_closedBall {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun b : Space 2 ↦ (‖b‖ ^ 4)⁻¹) (closedBall 0 R)ᶜ := by
  have hdim : (-4 : ℝ) < -(Module.finrank ℝ (Space 2) : ℝ) := by
    norm_num [finrank_eq_dim]
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).2 hdim

/-- The inverse-fourth radial tail outside a disc of radius `R > 0` integrates to `π / R²`.
This is the planar specialization of TauCeti's radial tail integral. -/
lemma integral_inv_norm_pow_four_compl_closedBall {R : ℝ} (hR : 0 < R) :
    ∫ b : Space 2 in (closedBall 0 R)ᶜ, (‖b‖ ^ 4)⁻¹ = π / R ^ 2 := by
  have hdim : (-4 : ℝ) < -(Module.finrank ℝ (Space 2) : ℝ) := by
    norm_num [finrank_eq_dim]
  simp_rw [← Real.rpow_ofNat, ← Real.rpow_neg (norm_nonneg _)]
  rw [TauCeti.integral_norm_rpow_compl_closedBall (mu := volume) hdim hR]
  norm_num [finrank_eq_dim, volume_metricBall_two_real, Real.rpow_neg hR.le]
  ring

/-- The plane integral of a power of the half-chord: for `0 ≤ R`,
`∫ √(R² - ‖b‖²)^(m+1) d²b = 2π R^(m+3) / (m + 3)` over `Space 2`. The integrand vanishes outside
the disc `‖b‖ ≤ R`, where `2 √(R² - ‖b‖²)` is the length of the chord of the ball of radius `R`
through `b` perpendicular to the plane; for `m = 0` this is the volume `2π R³ / 3` of a
half-ball. -/
lemma integral_sqrt_sq_sub_norm_sq_pow {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    ∫ b : Space 2, √(R ^ 2 - ‖b‖ ^ 2) ^ (m + 1) = 2 * π * R ^ (m + 3) / (m + 3) := by
  rw [integral_fun_norm_addHaar volume (fun r => √(R ^ 2 - r ^ 2) ^ (m + 1)), finrank_eq_dim,
    volume_metricBall_two_real]
  -- In polar coordinates the integrand vanishes beyond `R`, and `y √(R² - y²)^(m+1)` has the
  -- primitive `-√(R² - y²)^(m+3) / (m + 3)` on `(0, R)`.
  have hIoi : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • √(R ^ 2 - y ^ 2) ^ (m + 1) =
      ∫ y in (0 : ℝ)..R, y * √(R ^ 2 - y ^ 2) ^ (m + 1) := by
    rw [intervalIntegral.integral_of_le hR,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) R ⊆ Ioi 0)]
    · simp
    · rintro y ⟨hy, hyR⟩
      have hRy : R < y := not_le.1 fun h => hyR ⟨hy, h⟩
      rw [sqrt_eq_zero'.2 (by nlinarith), zero_pow (Nat.succ_ne_zero _), smul_zero]
  have hderiv : ∀ y ∈ Ioo 0 R, HasDerivAt (fun y => -(√(R ^ 2 - y ^ 2) ^ (m + 3) / (m + 3)))
      (y * √(R ^ 2 - y ^ 2) ^ (m + 1)) y := by
    rintro y ⟨hy0, hyR⟩
    have hpos : 0 < R ^ 2 - y ^ 2 := by nlinarith
    have hs : √(R ^ 2 - y ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
    have h1 : HasDerivAt (fun y : ℝ => R ^ 2 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub (R ^ 2)
    convert (((h1.sqrt hpos.ne').pow (m + 3)).div_const ((m : ℝ) + 3)).neg using 1
    field_simp
    push_cast
    ring
  have hcont : Continuous fun y : ℝ => √(R ^ 2 - y ^ 2) :=
    (continuous_const.sub (continuous_pow 2)).sqrt
  have hint : Continuous fun y : ℝ => y * √(R ^ 2 - y ^ 2) ^ (m + 1) :=
    continuous_id.mul (hcont.pow (m + 1))
  rw [hIoi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    ((hcont.pow _).div_const _).neg.continuousOn hderiv (hint.intervalIntegrable 0 R)]
  simp [sqrt_sq hR]
  field_simp

end Space
