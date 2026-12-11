/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.Basic
public import EpsilonEridani.Particles.Nuclei.Radius
public import Physlib.SpaceAndTime.Space.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import EpsilonEridani.Mathematics.Geometry.Sphere.PolarExtensions
import EpsilonEridani.SpaceAndTime.Space.SliceExtensions

/-!
# The nuclear thickness function

The *thickness function* of a nuclear density profile `ρ_A` is its integral along a straight
line through the nucleus,
`T_A(b) = ∫_ℝ ρ_A(b, z) dz`,
as a function of the impact parameter `b` in the transverse plane. It is the areal number
density of nucleons a projectile traversing the nucleus at impact parameter `b` meets, and it is
the geometric input of the multiple-scattering (Glauber) description of a nucleus: the
double-scattering shadowing correction, for instance, is an integral of `T_A²` over the
transverse plane.

The line is the third coordinate axis of `Space`, split off by Physlib's coordinate slice
`Space.slice 2 : Space ≃L[ℝ] ℝ × Space 2`; the transverse plane is `Space 2`. For a spherically
symmetric profile the choice of axis is immaterial.

Because a density profile is normalised to the mass number, so is its thickness function:
`∫ T_A(b) d²b = A`. For the hard sphere of radius `R` the line integral is elementary,
`T_A(b) = (3A / 2π R³) √(R² - ‖b‖²)`, which vanishes for `‖b‖ ≥ R` and gives the central
thickness `T_A(0) = 3A / (2π R²)`.

The `A^{1/3}` growth of nuclear thickness is not a law but a consequence of a geometric
hypothesis on the radius, `R_A = r₀ A^{1/3}`; that hypothesis is the predicate
`RadiusCubeRootScaling` (in `EpsilonEridani.Particles.Nuclei.Radius`), and under it the
hard-sphere central thickness is `(3 / 2π r₀²) A^{1/3}`.

## Main definitions

* `Nucleus.DensityProfile.thickness`: the thickness function `T_A : Space 2 → ℝ` of a density
  profile.

## Main statements

* `Nucleus.DensityProfile.thickness_nonneg`: `0 ≤ T_A(b)`.
* `Nucleus.DensityProfile.integrable_thickness`: the thickness function is integrable over the
  transverse plane.
* `Nucleus.DensityProfile.integral_thickness`: `∫ T_A(b) d²b = A`.
* `Nucleus.DensityProfile.hardSphere_thickness`: the closed form of the hard-sphere thickness,
  and `hardSphere_thickness_eq_zero_of_ge`: it vanishes for `R ≤ ‖b‖`.
* `Nucleus.DensityProfile.hardSphere_thickness_zero`: the hard-sphere central thickness
  `3A / (2π R²)`.
* `Nucleus.DensityProfile.hardSphere_thickness_zero_of_radiusCubeRootScaling`: under cube-root
  radius scaling, the hard-sphere central thickness is `(3 / 2π r₀²) A^{1/3}`.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* R. J. Glauber, *High-energy collision theory*, in Lectures in Theoretical Physics, vol. 1
  (Interscience, New York, 1959), p. 315.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Nuclei

open MeasureTheory Real Set

namespace Nucleus.DensityProfile

variable {nuc : Nucleus} (ρ : DensityProfile nuc)

/-- The thickness function `T_A(b) = ∫_ℝ ρ_A(b, z) dz` of a density profile: the integral of the
nucleon number density along the line through the point `b` of the transverse plane `Space 2`,
parallel to the third coordinate axis of `Space`. -/
def thickness (b : Space 2) : ℝ :=
  ∫ z : ℝ, ρ.density ((Space.slice 2).symm (z, b))

lemma thickness_def (b : Space 2) :
    ρ.thickness b = ∫ z : ℝ, ρ.density ((Space.slice 2).symm (z, b)) := (rfl)

/-- The thickness function is non-negative. -/
theorem thickness_nonneg (b : Space 2) : 0 ≤ ρ.thickness b :=
  integral_nonneg fun _ => ρ.density_nonneg _

/-- The thickness function is integrable over the transverse plane. -/
@[fun_prop]
theorem integrable_thickness : Integrable ρ.thickness :=
  (Space.integrable_comp_slice_symm ρ.integrable 2).integral_prod_right

/-- The thickness function integrates to the mass number over the transverse plane,
`∫ T_A(b) d²b = A`. -/
@[simp]
theorem integral_thickness : ∫ b, ρ.thickness b = nuc.massNumber := by
  simp_rw [thickness_def]
  rw [Space.integral_integral_slice_symm ρ.integrable 2, ρ.integral_density]

/-! ### The hard sphere -/

/-- The thickness function of the hard sphere of radius `R`:
`T_A(b) = (3A / 2π R³) √(R² - ‖b‖²)`. The square root vanishes for `‖b‖ ≥ R`, so this single
formula covers both the chord through the sphere and the lines that miss it. -/
theorem hardSphere_thickness (R : ℝ) (hR : 0 < R) (b : Space 2) :
    (hardSphere nuc R hR).thickness b =
      3 * nuc.massNumber / (2 * π * R ^ 3) * √(R ^ 2 - ‖b‖ ^ 2) := by
  simp only [thickness_def, hardSphere_density_apply]
  rcases le_or_gt ‖b‖ R with hb | hb
  · -- The line through `b` meets the ball `‖x‖ ≤ R` in the chord `|z| ≤ √(R² - ‖b‖²)`, on
    -- which the profile takes its interior value, the value at the centre.
    have hchord : (fun z : ℝ => hardSphereDensity nuc.massNumber R ‖(Space.slice 2).symm (z, b)‖) =
        (Icc (-√(R ^ 2 - ‖b‖ ^ 2)) √(R ^ 2 - ‖b‖ ^ 2)).indicator
          fun _ => hardSphereDensity nuc.massNumber R 0 := by
      ext z
      by_cases hz : ‖(Space.slice 2).symm (z, b)‖ ≤ R
      · rw [indicator_of_mem ((Space.norm_slice_symm_le_iff 2 hb z).1 hz),
          hardSphereDensity_of_le hz, hardSphereDensity_of_le hR.le]
      · rw [indicator_of_notMem (mt (Space.norm_slice_symm_le_iff 2 hb z).2 hz),
          hardSphereDensity_of_gt (not_le.1 hz)]
    have hs : -√(R ^ 2 - ‖b‖ ^ 2) ≤ √(R ^ 2 - ‖b‖ ^ 2) := by
      linarith [sqrt_nonneg (R ^ 2 - ‖b‖ ^ 2)]
    rw [hchord, integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le hs,
      smul_eq_mul, hardSphereDensity_of_le hR.le]
    field_simp
    ring
  · -- The line misses the ball, so the profile vanishes along all of it.
    have hmiss (z : ℝ) : hardSphereDensity nuc.massNumber R ‖(Space.slice 2).symm (z, b)‖ = 0 :=
      hardSphereDensity_of_gt (hb.trans_le (Space.norm_left_le_norm_slice_symm 2 z b))
    have hneg : R ^ 2 - ‖b‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg b]
    simp [hmiss, sqrt_eq_zero'.2 hneg]

/-- The hard-sphere thickness vanishes on lines that miss or touch the sphere, `R ≤ ‖b‖`. -/
theorem hardSphere_thickness_eq_zero_of_ge (R : ℝ) (hR : 0 < R) {b : Space 2} (hb : R ≤ ‖b‖) :
    (hardSphere nuc R hR).thickness b = 0 := by
  rw [hardSphere_thickness, sqrt_eq_zero'.2 (by nlinarith), mul_zero]

/-- The central thickness of the hard sphere of radius `R`, `T_A(0) = 3A / (2π R²)`. -/
theorem hardSphere_thickness_zero (R : ℝ) (hR : 0 < R) :
    (hardSphere nuc R hR).thickness 0 = 3 * nuc.massNumber / (2 * π * R ^ 2) := by
  rw [hardSphere_thickness, norm_zero, zero_pow two_ne_zero, sub_zero, sqrt_sq hR.le]
  field_simp

/-- Under cube-root radius scaling `R_A = r₀ A^{1/3}`, the central thickness of the hard sphere
grows as the cube root of the mass number: `T_A(0) = (3 / 2π r₀²) A^{1/3}`. -/
theorem hardSphere_thickness_zero_of_radiusCubeRootScaling {radius : Nucleus → ℝ} {r₀ : ℝ}
    (h : RadiusCubeRootScaling radius r₀) (nuc : Nucleus) (hR : 0 < radius nuc) :
    (hardSphere nuc (radius nuc) hR).thickness 0 =
      3 / (2 * π * r₀ ^ 2) * (nuc.massNumber : ℝ) ^ (1 / 3 : ℝ) := by
  -- Name the cube root `t = A^{1/3}` and rewrite `A = t³`, so that `field_simp` sees a
  -- polynomial identity in `t` rather than `rpow` terms.
  obtain ⟨t, ht0, hT, hA⟩ : ∃ t : ℝ, 0 < t ∧ (nuc.massNumber : ℝ) ^ (1 / 3 : ℝ) = t ∧
      (nuc.massNumber : ℝ) = t ^ 3 := by
    refine ⟨_, rpow_pos_of_pos nuc.cast_massNumber_pos _, rfl, ?_⟩
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hrad := h.eq nuc
  have hr₀ : r₀ ≠ 0 := by
    rintro rfl
    simp [hrad] at hR
  rw [hardSphere_thickness_zero, hrad, hT, hA]
  field_simp

end Nucleus.DensityProfile

end Nuclei
end Particles
end EpsilonEridani
