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
import EpsilonEridani.Mathematics.MeasureTheory.Constructions.BorelSpace.MetricExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Exp.Decay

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

The radial shape of the density carries over to the thickness. A profile that does not increase
with the distance from the origin, `‖x‖ ≤ ‖y‖ → ρ_A(y) ≤ ρ_A(x)` (the hard-sphere, Gaussian and
Woods–Saxon profiles, by `hardSphere_density_le_of_norm_le`, `gaussian_density_le_of_norm_le` and
`woodsSaxon_density_le_of_norm_le`), is integrable along every line parallel to the beam
(third) axis, the central one included: it is at most `(4ρ(0) + 3A/π) (1 + r)^{-3}` at distance
`r` (`density_le_mul_one_add_norm_rpow`). Its thickness does not increase with the impact
parameter, so it is largest on the line through the centre, and is at most `A / (π ‖b‖²)` at
impact parameter `b`; it is therefore bounded and vanishes at infinity, the two hypotheses under
which the overlap of two nuclei vanishes at large separation (`tendsto_overlap_cocompact`).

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
* `Nucleus.DensityProfile.integral_thickness_div_massNumber`: `∫ T_A(b) / A d²b = 1`, so
  `T_A / A` is a probability density on the transverse plane.
* `Nucleus.DensityProfile.thickness_le_of_norm_le`: for a profile that does not increase with
  the distance from the origin, `‖b‖ ≤ ‖b'‖ → T_A(b') ≤ T_A(b)`; hence
  `bddAbove_range_thickness`: `T_A` is bounded by its central value `T_A(0)`.
* `Nucleus.DensityProfile.thickness_mul_le_massNumber`: for such a profile,
  `T_A(b) · π ‖b‖² ≤ A`, and `tendsto_thickness_cocompact`: `T_A(b) → 0` as `‖b‖ → ∞`.
* `Nucleus.DensityProfile.woodsSaxon_thickness`: the central density times the line integral
  of the unit Woods–Saxon profile.
* `Nucleus.DensityProfile.hardSphere_thickness`: the closed form of the hard-sphere thickness,
  and `hardSphere_thickness_eq_zero_of_ge`: it vanishes for `R ≤ ‖b‖`.
* `Nucleus.DensityProfile.hardSphere_thickness_zero`: the hard-sphere central thickness
  `3A / (2π R²)`.
* `Nucleus.DensityProfile.hardSphere_thickness_zero_of_radiusCubeRootScaling`: under cube-root
  radius scaling, the hard-sphere central thickness is `(3 / 2π r₀²) A^{1/3}`.

## References

The Woods–Saxon line integrability estimate uses TauCeti's `TauCeti.integrable_exp_neg_mul_abs`.

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* R. J. Glauber, *High-energy collision theory*, in Lectures in Theoretical Physics, vol. 1
  (Interscience, New York, 1959), p. 315.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Nuclei

open MeasureTheory Real Set Filter Topology

/-- The Woods–Saxon profile with positive diffuseness is integrable along each coordinate line.
Thus the line integral defining Woods–Saxon thickness is finite at every impact parameter. -/
@[fun_prop]
lemma integrable_woodsSaxonDensity_slice_symm {d : ℕ} (i : Fin d.succ) (ρ₀ R : ℝ) {a : ℝ}
    (ha : 0 < a) (b : Space d) :
    Integrable fun z : ℝ => woodsSaxonDensity ρ₀ R a ‖(Space.slice i).symm (z, b)‖ :=
  integrable_woodsSaxonDensity_of_le ρ₀ R ha.le (by fun_prop)
    (.of_forall fun z => Space.abs_right_le_norm_slice_symm i z b)
    (TauCeti.integrable_exp_neg_mul_abs (inv_pos.mpr ha))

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

/-- The thickness function per nucleon, `T_A(b) / A`, is non-negative. -/
theorem thickness_div_massNumber_nonneg (b : Space 2) : 0 ≤ ρ.thickness b / nuc.massNumber :=
  div_nonneg (ρ.thickness_nonneg b) (Nat.cast_nonneg _)

/-- The thickness function per nucleon, `T_A(b) / A`, is integrable over the transverse plane. -/
@[fun_prop]
theorem integrable_thickness_div_massNumber :
    Integrable fun b => ρ.thickness b / nuc.massNumber :=
  ρ.integrable_thickness.div_const _

/-- The thickness function per nucleon integrates to one over the transverse plane,
`∫ T_A(b) / A d²b = 1`. -/
theorem integral_thickness_div_massNumber : ∫ b, ρ.thickness b / nuc.massNumber = 1 := by
  rw [integral_div, ρ.integral_thickness, div_self nuc.cast_massNumber_pos.ne']

/-- The law on the transverse plane with density `T_A(b) / A` is a probability measure. -/
instance : IsProbabilityMeasure
    (volume.withDensity fun b => ENNReal.ofReal (ρ.thickness b / nuc.massNumber)) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ ρ.thickness_div_massNumber_nonneg) ρ.integral_thickness_div_massNumber

/-! ### Radially decreasing profiles -/

section RadiallyDecreasing

variable {ρ}
variable (hρ : ∀ ⦃x y : Space⦄, ‖x‖ ≤ ‖y‖ → ρ.density y ≤ ρ.density x)
include hρ

/-- A density profile that does not increase with the distance from the origin is integrable
along every line parallel to the third coordinate axis, the line through the centre included. -/
theorem integrable_density_slice_symm (b : Space 2) :
    Integrable fun z : ℝ => ρ.density ((Space.slice 2).symm (z, b)) := by
  -- Dominate by `C (1 + |z|)⁻³`: the profile is at most `C (1 + ‖p‖)⁻³`
  -- (`density_le_mul_one_add_norm_rpow`), and the point `p` lies at distance at least `|z|` from
  -- the origin.
  have hdom : Integrable fun z : ℝ =>
      (4 * ρ.density 0 + 3 * nuc.massNumber / π) * (1 + ‖z‖) ^ (-3 : ℝ) :=
    (integrable_one_add_norm (by norm_num)).const_mul _
  refine hdom.mono' ((measurable_of_norm_le_imp_le hρ).comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (ρ.density_nonneg _)]
  refine (density_le_mul_one_add_norm_rpow hρ _).trans ?_
  have hC : 0 ≤ 4 * ρ.density 0 + 3 * nuc.massNumber / π := by
    have := ρ.density_nonneg 0
    positivity
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)) hC
  rw [Real.norm_eq_abs]
  gcongr
  exact Space.abs_right_le_norm_slice_symm 2 z b

/-- The thickness function of a density profile that does not increase with the distance from the
origin does not increase with the impact parameter: `‖b‖ ≤ ‖b'‖ → T_A(b') ≤ T_A(b)`. In
particular it depends on `b` only through `‖b‖`. -/
theorem thickness_le_of_norm_le {b b' : Space 2} (h : ‖b‖ ≤ ‖b'‖) :
    ρ.thickness b' ≤ ρ.thickness b := by
  rw [thickness_def, thickness_def]
  refine integral_mono (integrable_density_slice_symm hρ b') (integrable_density_slice_symm hρ b)
    fun z => hρ ?_
  rw [Space.norm_slice_symm_eq, Space.norm_slice_symm_eq]
  gcongr

/-- The thickness function of a density profile that does not increase with the distance from the
origin is bounded, by its value `T_A(0)` on the line through the centre. -/
theorem bddAbove_range_thickness : BddAbove (range ρ.thickness) :=
  ⟨ρ.thickness 0, by
    rintro _ ⟨b, rfl⟩
    exact thickness_le_of_norm_le hρ (by simp)⟩

/-- For a density profile that does not increase with the distance from the origin, the
thickness at impact parameter `b` is at most `A / (π ‖b‖²)`: it is at least `T_A(b)` on the disc
of radius `‖b‖`, and integrates to the mass number. -/
theorem thickness_mul_le_massNumber (b : Space 2) :
    ρ.thickness b * (π * ‖b‖ ^ 2) ≤ nuc.massNumber := by
  have h := mul_measureReal_le_integral_of_le_on (.of_forall ρ.thickness_nonneg)
    ρ.integrable_thickness (s := Metric.closedBall 0 ‖b‖)
    fun _ hx => thickness_le_of_norm_le hρ (mem_closedBall_zero_iff.1 hx)
  rwa [Space.volume_real_closedBall_two _ (norm_nonneg b), ρ.integral_thickness] at h

/-- The thickness function of a density profile that does not increase with the distance from the
origin vanishes at large impact parameter. -/
theorem tendsto_thickness_cocompact : Tendsto ρ.thickness (cocompact (Space 2)) (𝓝 0) := by
  have hlim : Tendsto (fun b : Space 2 => (nuc.massNumber : ℝ) / (π * ‖b‖ ^ 2))
      (cocompact (Space 2)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop pi_pos
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall ρ.thickness_nonneg) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with b hb
  rw [le_div_iff₀ (by positivity)]
  exact thickness_mul_le_massNumber hρ b

end RadiallyDecreasing

/-! ### The Woods–Saxon profile -/

/-- For positive diffuseness, the Woods–Saxon thickness is the central density times the
line integral of the unit profile at the given impact parameter. -/
theorem woodsSaxon_thickness (R a : ℝ) (ha : 0 < a) (b : Space 2) :
    (woodsSaxon nuc R a ha).thickness b = woodsSaxonCentralDensity nuc.massNumber R a *
      ∫ z : ℝ, woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖ := by
  simp_rw [thickness_def, woodsSaxon_density_apply, woodsSaxonDensity_eq_mul
    (woodsSaxonCentralDensity nuc.massNumber R a), integral_const_mul]

/-! ### The hard sphere -/

/-- The thickness function of the hard sphere of radius `R`:
`T_A(b) = (3A / 2π R³) √(R² - ‖b‖²)`. The square root vanishes for `‖b‖ ≥ R`, so this single
formula covers both the chord through the sphere and the lines that miss it. -/
theorem hardSphere_thickness (R : ℝ) (hR : 0 < R) (b : Space 2) :
    (hardSphere nuc R hR).thickness b =
      3 * nuc.massNumber / (2 * π * R ^ 3) * √(R ^ 2 - ‖b‖ ^ 2) := by
  simp only [thickness_def, hardSphere_density_apply]
  have h (z : ℝ) := congrFun (hardSphereDensity_norm_eq_indicator nuc.massNumber R)
    ((Space.slice 2).symm (z, b))
  simp_rw [h]
  rw [Space.integral_indicator_closedBall_slice_symm 2 hR.le, smul_eq_mul]
  ring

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
  have hr₀ : r₀ ≠ 0 := (h.coeff_pos_of_radius_pos nuc hR).ne'
  rw [hardSphere_thickness_zero, hrad, hT, hA]
  field_simp

end Nucleus.DensityProfile

end Nuclei
end Particles
end EpsilonEridani
