/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Geometry.PathLength.HardSphere
public import EpsilonEridani.Particles.Nuclei.Density.Thickness
public import EpsilonEridani.Particles.Nuclei.Radius
import EpsilonEridani.Mathematics.Geometry.Sphere.PolarExtensions
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Density-weighted production and nuclear mass-number scaling

With uniform incident flux in the nuclear rest frame, the probability of producing a parton
at a point is proportional to the local nucleon number density. The production-point law
`productionPointMeasure` therefore has density `ρ_A / A` with respect to volume, using the
existing `Nucleus.DensityProfile`. For a hard sphere it is precisely the uniform probability
measure on the ball, independently of the mass number at fixed radius.

The same law is that of the position of one nucleon in the nucleus. Its marginal in the plane
transverse to the third axis has density `T_A / A`, with `T_A` the nuclear thickness function
(`map_snd_slice_productionPointMeasure`), so the average over the nucleon position of an amplitude
that depends only on the transverse position is an integral against `T_A / A`
(`integral_comp_snd_slice_productionPointMeasure`).

The path-length moments for a family of hard spheres with `R_A = r₀ A^(1/3)` consequently scale
as `A^(n/3)` at order `n`. In particular the first two moments are `(3 r₀ / 4) A^(1/3)` and
`(4 r₀² / 5) A^(2/3)`. These are the geometry factors multiplying a local attenuation rate
proportional to path length and a coherent loss proportional to squared path length.

## References

* A. Accardi, F. Arleo, W. K. Brooks, D. D'Enterria, V. Muccifora, *Parton propagation and
  fragmentation in QCD matter*, Riv. Nuovo Cim. 32 (2009) 439, §6.3.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped ENNReal

namespace EpsilonEridani.Nuclear.Medium.Geometry

open Particles.Nuclei

/-- The spatial probability density for production under uniform incident flux. -/
def productionPointDensity {nuc : Nucleus} (ρ : nuc.DensityProfile) : Space → ℝ :=
  fun x => ρ.density x / nuc.massNumber

/-- The production-point density is the nucleon number density divided by the mass number. -/
lemma productionPointDensity_def {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    productionPointDensity ρ = fun x => ρ.density x / nuc.massNumber := (rfl)

/-- The production-point density is nonnegative everywhere. -/
@[simp]
lemma productionPointDensity_nonneg {nuc : Nucleus} (ρ : nuc.DensityProfile) (x : Space) :
    0 ≤ productionPointDensity ρ x := by
  rw [productionPointDensity_def]
  exact div_nonneg (ρ.density_nonneg x) (Nat.cast_nonneg _)

/-- The production-point density is integrable over space. -/
@[fun_prop]
lemma integrable_productionPointDensity {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    Integrable (productionPointDensity ρ) := by
  rw [productionPointDensity_def]
  exact ρ.integrable.div_const _

/-- The production-point density has total integral one. -/
@[simp]
lemma integral_productionPointDensity {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    ∫ x, productionPointDensity ρ x = 1 := by
  rw [productionPointDensity_def, integral_div, ρ.integral_density,
    div_self nuc.cast_massNumber_pos.ne']

/-- The probability law of the production point for uniform incident flux. The nucleon number
density of the target is normalized by its positive mass number. -/
def productionPointMeasure {nuc : Nucleus} (ρ : nuc.DensityProfile) : Measure Space :=
  volume.withDensity fun x => ENNReal.ofReal (productionPointDensity ρ x)

/-- The production-point law expressed as a measure with a normalized density. -/
lemma productionPointMeasure_def {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    productionPointMeasure ρ =
      volume.withDensity (fun x => ENNReal.ofReal (productionPointDensity ρ x)) := (rfl)

/-- The production-point law of a normalized nuclear density is a probability measure. -/
instance {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    IsProbabilityMeasure (productionPointMeasure ρ) := by
  rw [productionPointMeasure_def]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ (productionPointDensity_nonneg ρ)) (integral_productionPointDensity ρ)

/-- Every volume-null set is null for the production-point law. -/
theorem productionPointMeasure_absolutelyContinuous {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    productionPointMeasure ρ ≪ volume := by
  rw [productionPointMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The probability of production in a spatial region is the integral of the number density over
that region, divided by the mass number. -/
theorem productionPointMeasure_real_apply {nuc : Nucleus} (ρ : nuc.DensityProfile)
    {s : Set Space} (hs : NullMeasurableSet s volume) :
    (productionPointMeasure ρ).real s = (∫ x in s, ρ.density x) / nuc.massNumber := by
  rw [productionPointMeasure_def, TauCeti.MeasureTheory.measureReal_withDensity_ofReal,
    productionPointDensity_def, integral_div]
  · exact ae_of_all _ (productionPointDensity_nonneg ρ)
  · exact hs
  · exact (integrable_productionPointDensity ρ).aemeasurable.mono_measure Measure.restrict_le_self

/-- An expectation over production points is the spatial integral weighted by the local density
and divided by the mass number. -/
theorem integral_productionPointMeasure {nuc : Nucleus} (ρ : nuc.DensityProfile)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Space → G) :
    ∫ x, f x ∂productionPointMeasure ρ = ∫ x, (ρ.density x / nuc.massNumber) • f x := by
  rw [productionPointMeasure_def]
  simpa only [productionPointDensity_def] using
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (integrable_productionPointDensity ρ).aemeasurable
      (ae_of_all _ (productionPointDensity_nonneg ρ)) f

/-- The transverse position of a production point is distributed as `T_A(b) / A`: the marginal of
the production-point law in the plane transverse to the third axis has the thickness function
divided by the mass number as its density. -/
theorem map_snd_slice_productionPointMeasure {nuc : Nucleus} (ρ : nuc.DensityProfile) :
    (productionPointMeasure ρ).map (fun x => (Space.slice 2 x).2) =
      volume.withDensity fun b => ENNReal.ofReal (ρ.thickness b / nuc.massNumber) := by
  have hproj : Measurable fun x : Space => (Space.slice 2 x).2 := by fun_prop
  have hnonneg (b : Space 2) : 0 ≤ ρ.thickness b / nuc.massNumber :=
    div_nonneg (ρ.thickness_nonneg b) (Nat.cast_nonneg _)
  have hint : Integrable fun b => ρ.thickness b / nuc.massNumber :=
    ρ.integrable_thickness.div_const _
  have : IsProbabilityMeasure
      (volume.withDensity fun b => ENNReal.ofReal (ρ.thickness b / nuc.massNumber)) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (ae_of_all _ hnonneg) (by
      rw [integral_div, ρ.integral_thickness, div_self nuc.cast_massNumber_pos.ne'])
  have : IsProbabilityMeasure ((productionPointMeasure ρ).map fun x => (Space.slice 2 x).2) :=
    Measure.isProbabilityMeasure_map hproj.aemeasurable
  ext s hs
  rw [← measureReal_eq_measureReal_iff, map_measureReal_apply hproj hs,
    productionPointMeasure_real_apply ρ (hproj hs).nullMeasurableSet,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ hnonneg)
      hs.nullMeasurableSet hint.aemeasurable.restrict, integral_div]
  congr 1
  -- Fubini over the lines parallel to the third axis: each lies inside or outside the cylinder
  -- over `s`, according to whether its transverse position is in `s`.
  rw [← integral_indicator (hproj hs), ← integral_indicator hs,
    ← Space.integral_integral_slice_symm (ρ.integrable.indicator (hproj hs)) 2]
  congr 1 with b
  by_cases hb : b ∈ s <;> simp [hb, indicator, Nucleus.DensityProfile.thickness_def]

/-- An expectation over production points of a function of the transverse position alone is its
integral over the transverse plane, weighted by the thickness function divided by the mass
number. -/
theorem integral_comp_snd_slice_productionPointMeasure {nuc : Nucleus} (ρ : nuc.DensityProfile)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Space 2 → G}
    (hf : AEStronglyMeasurable f) :
    ∫ x, f (Space.slice 2 x).2 ∂productionPointMeasure ρ =
      ∫ b, (ρ.thickness b / nuc.massNumber) • f b := by
  have hmap := map_snd_slice_productionPointMeasure ρ
  rw [← integral_map (φ := fun x : Space => (Space.slice 2 x).2) (by fun_prop)
    (hmap ▸ hf.mono_ac (withDensity_absolutelyContinuous _ _)), hmap,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (ρ.integrable_thickness.div_const _).aemeasurable
      (ae_of_all _ fun b => div_nonneg (ρ.thickness_nonneg b) (Nat.cast_nonneg _))]

/-- For a hard-sphere profile, density-weighted production is uniform in the closed ball. -/
@[simp]
theorem productionPointMeasure_hardSphere (nuc : Nucleus) {R : ℝ} (hR : 0 < R) :
    productionPointMeasure (Nucleus.DensityProfile.hardSphere nuc R hR) =
      volume[|closedBall (0 : Space) R] := by
  let B := closedBall (0 : Space) R
  let c : ℝ≥0∞ := ENNReal.ofReal (3 * (nuc.massNumber : ℝ) / (4 * π * R ^ 3) / nuc.massNumber)
  have hf : (fun x => ENNReal.ofReal
      (productionPointDensity (Nucleus.DensityProfile.hardSphere nuc R hR) x)) =
      B.indicator (fun _ => c) := by
    have hd : (Nucleus.DensityProfile.hardSphere nuc R hR).density =
        B.indicator (fun _ => 3 * (nuc.massNumber : ℝ) / (4 * π * R ^ 3)) := by
      funext x
      rw [Nucleus.DensityProfile.hardSphere_density_apply]
      exact congrFun (hardSphereDensity_norm_eq_indicator nuc.massNumber R) x
    rw [productionPointDensity_def, hd]
    exact (Set.indicator_comp_of_zero
      (g := fun y : ℝ => ENNReal.ofReal (y / nuc.massNumber)) (by simp)).symm
  have hμ : productionPointMeasure (Nucleus.DensityProfile.hardSphere nuc R hR) =
      c • volume.restrict B := by
    rw [productionPointMeasure_def, hf, withDensity_indicator measurableSet_closedBall,
      withDensity_const]
  -- The probability measure's total mass fixes `c` without computing `c` or `volume B`.
  have hc : c * volume B = 1 := by
    have h := measure_univ (μ := productionPointMeasure
      (Nucleus.DensityProfile.hardSphere nuc R hR))
    rwa [hμ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] at h
  rw [hμ, ENNReal.eq_inv_of_mul_eq_one_left hc, ProbabilityTheory.cond]

variable {ν : Measure Space} [IsProbabilityMeasure ν]

/-- Under `R_A = r₀ A^(1/3)`, the `n`-th path-length moment for density-weighted production
in a hard sphere is a constant times `A^(n/3)`. -/
theorem moment_id_pathLengthDistribution_hardSphere_of_radiusCubeRootScaling
    {radius : Nucleus → ℝ} {r₀ : ℝ} (h : RadiusCubeRootScaling radius r₀)
    (nuc : Nucleus) (hR : 0 < radius nuc) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (n : ℕ) :
    moment id n (pathLengthDistribution (closedBall (0 : Space) (radius nuc))
      (productionPointMeasure (Nucleus.DensityProfile.hardSphere nuc (radius nuc) hR)) ν) =
        (3 * 2 ^ n * r₀ ^ n / ((n + 1) * (n + 3))) *
          (nuc.massNumber : ℝ) ^ ((n : ℝ) / 3) := by
  have he : (1 / 3 : ℝ) * n = (n : ℝ) / 3 := by ring
  rw [productionPointMeasure_hardSphere, moment_id_pathLengthDistribution_closedBall_cond hR hν,
    h.eq nuc, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), he]
  ring

/-- The mean path length for a hard sphere with cube-root radius scaling is
`(3 r₀ / 4) A^(1/3)`. -/
theorem moment_id_one_pathLengthDistribution_hardSphere_of_radiusCubeRootScaling
    {radius : Nucleus → ℝ} {r₀ : ℝ} (h : RadiusCubeRootScaling radius r₀)
    (nuc : Nucleus) (hR : 0 < radius nuc) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    moment id 1 (pathLengthDistribution (closedBall (0 : Space) (radius nuc))
      (productionPointMeasure (Nucleus.DensityProfile.hardSphere nuc (radius nuc) hR)) ν) =
        (3 * r₀ / 4) * (nuc.massNumber : ℝ) ^ (1 / 3 : ℝ) := by
  rw [moment_id_pathLengthDistribution_hardSphere_of_radiusCubeRootScaling h nuc hR hν]
  push_cast
  ring

/-- The second path-length moment for a hard sphere with cube-root radius scaling is
`(4 r₀² / 5) A^(2/3)`. -/
theorem moment_id_two_pathLengthDistribution_hardSphere_of_radiusCubeRootScaling
    {radius : Nucleus → ℝ} {r₀ : ℝ} (h : RadiusCubeRootScaling radius r₀)
    (nuc : Nucleus) (hR : 0 < radius nuc) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    moment id 2 (pathLengthDistribution (closedBall (0 : Space) (radius nuc))
      (productionPointMeasure (Nucleus.DensityProfile.hardSphere nuc (radius nuc) hR)) ν) =
        (4 * r₀ ^ 2 / 5) * (nuc.massNumber : ℝ) ^ (2 / 3 : ℝ) := by
  rw [moment_id_pathLengthDistribution_hardSphere_of_radiusCubeRootScaling h nuc hR hν]
  push_cast
  ring

end EpsilonEridani.Nuclear.Medium.Geometry
