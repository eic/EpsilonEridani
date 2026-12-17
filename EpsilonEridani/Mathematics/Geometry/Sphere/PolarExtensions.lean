/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Sphere.Polar

/-!
# Fubini over a coordinate slice of `Space`, and the plane integral of a half-chord

Extensions to `PhyslibAlpha.Mathematics.Geometry.Sphere.Polar`. That module proves that the
coordinate slice `Space.slice i : Space d.succ ≃L[ℝ] ℝ × Space d`, which splits off the `i`-th
coordinate, preserves volume (`Sphere3.slice_measurePreserving`). This file records the same
for its inverse, and the resulting Fubini identity: an integrable function on `Space d.succ`,
written in the coordinates `(z, b)` of `ℝ × Space d`, is integrable on the product, and its
integral is the iterated integral over the line coordinate `z` and then the remaining
coordinates `b`.

In polar coordinates on the plane `Space 2` (Mathlib's `integral_fun_norm_addHaar`), it also
integrates the powers of the half-chord `√(R² - ‖b‖²)` of the ball of radius `R` over the
transverse plane. Combined with the slice, this integrates over a ball a function that depends
only on the chord through a point and the position along it.

## Main statements

* `Sphere3.slice_symm_measurePreserving`: the inverse coordinate slice preserves volume.
* `Space.integrable_comp_slice_symm`: an integrable function on `Space d.succ`, composed with
  the inverse slice, is integrable on `ℝ × Space d`.
* `Space.integral_integral_slice_symm`: `∫ b, ∫ z, f ((slice i).symm (z, b)) = ∫ x, f x`.
* `Space.integral_sqrt_sq_sub_norm_sq_pow`: in polar coordinates on `Space 2`,
  `∫ √(R² - ‖b‖²)^(m+1) d²b = 2π R^(m+3) / (m + 3)`.
-/

public section

open MeasureTheory

namespace Sphere3

/-- The inverse of the coordinate slice, `ℝ × Space d ≃ Space d.succ`, preserves volume. -/
lemma slice_symm_measurePreserving {d : ℕ} (i : Fin d.succ) :
    MeasurePreserving (Space.slice i).symm (volume : Measure (ℝ × Space d))
      (volume : Measure (Space d.succ)) := by
  have h := (slice_measurePreserving i).symm (Space.slice i).toHomeomorph.toMeasurableEquiv
  rwa [Homeomorph.toMeasurableEquiv_symm_coe, ContinuousLinearEquiv.coe_symm_toHomeomorph] at h

end Sphere3

namespace Space

variable {E : Type*} [NormedAddCommGroup E] {d : ℕ}

/-- An integrable function on `Space d.succ`, written in the coordinates `(z, b)` of
`ℝ × Space d` split off by the `i`-th coordinate slice, is integrable on the product. -/
lemma integrable_comp_slice_symm {f : Space d.succ → E} (hf : Integrable f) (i : Fin d.succ) :
    Integrable fun p : ℝ × Space d => f ((slice i).symm p) :=
  ((Sphere3.slice_symm_measurePreserving i).integrable_comp_emb
    (slice_symm_measurableEmbedding i)).2 hf

/-- Fubini over a coordinate slice: the integral of an integrable function on `Space d.succ`
is its iterated integral along the `i`-th coordinate line `z` and then over the remaining
coordinates `b`. -/
lemma integral_integral_slice_symm [NormedSpace ℝ E] {f : Space d.succ → E} (hf : Integrable f)
    (i : Fin d.succ) :
    ∫ b : Space d, ∫ z : ℝ, f ((slice i).symm (z, b)) = ∫ x, f x := by
  rw [← (Sphere3.slice_symm_measurePreserving i).integral_comp
    (slice_symm_measurableEmbedding i) f, Measure.volume_eq_prod,
    integral_prod_symm _ (integrable_comp_slice_symm hf i)]

open Real Set in
/-- The plane integral of a power of the half-chord: for `0 ≤ R`,
`∫ √(R² - ‖b‖²)^(m+1) d²b = 2π R^(m+3) / (m + 3)` over `Space 2`. The integrand vanishes outside
the disc `‖b‖ ≤ R`, where `2 √(R² - ‖b‖²)` is the length of the chord of the sphere of radius `R`
through `b` parallel to the third axis; for `m = 0` this is the volume `2π R³ / 3` of a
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
