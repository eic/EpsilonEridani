/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.Thickness
import EpsilonEridani.Mathematics.Analysis.Normed.Group.Indicator
import EpsilonEridani.Mathematics.SpecialFunctions.Sigmoid.Integral
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Sharp-surface limit of the Woods–Saxon thickness

For a fixed positive half-density radius and fixed mass number, the thickness of the
Woods–Saxon profile converges uniformly to the hard-sphere thickness as the diffuseness
vanishes. The bound also applies to lines tangent to the hard sphere.

R. D. Woods and D. S. Saxon introduced the radial form `1 / (1 + exp ((r - R) / a))`
for the optical potential in *Diffuse Surface Optical Model for Nucleon-Nuclei Scattering*,
Phys. Rev. 95 (1954), 577. See `EpsilonEridani.Particles.Nuclei.Density.Basic` for the density
convention and its normalization to the mass number.

At fixed radius and mass number, the thickness error is uniformly `O(√a)` as the diffuseness
`a` decreases to zero. Smoothing the edge contributes terms of order `√a` and `a`, and the
change in density normalization contributes a term of order `a`.

The estimates use Mathlib's radial integration formula `integral_fun_norm_addHaar` and
Gaussian integral `integral_gaussian`, and TauCeti's square-root bound
`Real.abs_sqrt_sub_sqrt_le` and two-sided exponential integral `TauCeti.integral_exp_neg_mul_abs`.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei

open MeasureTheory Real Set Filter Topology

private lemma abs_integral_woodsSaxonDensity_slice_sub_le {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a) (b : Space 2) :
    |(∫ z : ℝ, woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖) -
      ∫ z : ℝ, (Metric.closedBall 0 R).indicator (fun _ => 1) ((Space.slice 2).symm (z, b))| ≤
      2 * √(π * (4 * R * a)) + 8 * a := by
  let f : ℝ → ℝ := fun z => woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖
  let g : ℝ → ℝ := fun z => (Metric.closedBall 0 R).indicator (fun _ => 1)
    ((Space.slice 2).symm (z, b))
  have hf : Integrable f := integrable_woodsSaxonDensity_slice_symm 2 1 R ha b
  have hg : Integrable g := Space.integrable_indicator_closedBall_slice_symm 2 R b 1
  calc
    _ = |∫ z, (f z - g z)| := by rw [integral_sub hf hg]
    _ ≤ ∫ z, |f z - g z| := abs_integral_le_integral_abs
    _ ≤ _ := by
      have hnorm (z : ℝ) : ‖(Space.slice 2).symm (z, b)‖ = √(z ^ 2 + ‖b‖ ^ 2) := by
        simp only [Space.norm_slice_symm_eq, Real.norm_eq_abs, sq_abs]
      have hindicator (z : ℝ) :
          g z = (Iic R).indicator (fun _ => (1 : ℝ)) ‖(Space.slice 2).symm (z, b)‖ :=
        indicator_closedBall_zero_norm R (fun _ => 1) _
      simp_rw [f, hindicator, woodsSaxonDensity_def, one_mul, hnorm]
      exact integral_abs_sigmoid_sub_indicator_sqrt_sq_add_sq_le hR ha

namespace Nucleus.DensityProfile

/-- At fixed mass number, positive half-density radius, and positive diffuseness, the Woods–Saxon
thickness differs from the hard-sphere thickness by at most the displayed bound. The first two terms
inside the parentheses bound the error from smoothing the edge. The last bounds the error from
normalizing the density. The estimate holds at every impact parameter. -/
theorem abs_woodsSaxon_thickness_sub_hardSphere_thickness_le (nuc : Nucleus) {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a) (b : Space 2) :
    |(woodsSaxon nuc R a ha).thickness b - (hardSphere nuc R hR).thickness b| ≤
      (3 * nuc.massNumber / (2 * π * R ^ 3)) *
        (2 * √(π * (4 * R * a)) + 8 * a + 24 * a * (R + 4 * a) ^ 2 / R ^ 2) := by
  let m : ℝ := nuc.massNumber
  let U := woodsSaxonUnitDensityIntegral R a
  let V := 4 / 3 * π * R ^ 3
  let c := √(R ^ 2 - ‖b‖ ^ 2)
  let f : ℝ → ℝ := fun z => woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖
  let g : ℝ → ℝ := fun z => (Metric.closedBall 0 R).indicator (fun _ => 1)
    ((Space.slice 2).symm (z, b))
  have hm : 0 < m := nuc.cast_massNumber_pos
  have hU : 0 < U := woodsSaxonUnitDensityIntegral_pos R ha
  have hV : 0 < V := by dsimp [V]; positivity
  have hg_int : ∫ z, g z = 2 * c := by
    simpa only [smul_eq_mul, mul_one] using
      Space.integral_indicator_closedBall_slice_symm 2 hR.le b (1 : ℝ)
  have hc : 0 ≤ 2 * c := by dsimp [c]; positivity
  have hc' : 2 * c ≤ 2 * R := by
    gcongr
    exact sqrt_le_left hR.le |>.2 (by linarith [sq_nonneg ‖b‖])
  have hw : m / U ≤ 2 * m / V := by
    simpa only [woodsSaxonCentralDensity_def] using woodsSaxonCentralDensity_le m hm.le hR ha
  have hwoods : (woodsSaxon nuc R a ha).thickness b = m / U * ∫ z, f z := by
    simpa only [woodsSaxonCentralDensity_def, m, U, f] using
      (woodsSaxon_thickness (nuc := nuc) R a ha b)
  have hhard : (hardSphere nuc R hR).thickness b = m / V * ∫ z, g z := by
    rw [hardSphere_thickness R hR, hg_int]
    dsimp [m, V]
    ring
  -- Subtract the two thicknesses at the same normalization first, then bound the correction
  -- from changing the normalization using the hard-sphere chord length.
  have hsplit :
      m / U * (∫ z, f z) - m / V * (∫ z, g z) =
        m / U * ((∫ z, f z) - ∫ z, g z) + (m / U - m / V) * (∫ z, g z) := by ring
  rw [hwoods, hhard, hsplit, hg_int]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_of_nonneg (div_nonneg hm.le hU.le), abs_of_nonneg hc]
  calc
    _ ≤ (2 * m / V) * (2 * √(π * (4 * R * a)) + 8 * a) +
        ((2 * m / V) * (16 * π * a * (R + 4 * a) ^ 2) / V) * (2 * R) := by
      have hpoint : |(∫ z, f z) - ∫ z, g z| ≤ 2 * √(π * (4 * R * a)) + 8 * a :=
        abs_integral_woodsSaxonDensity_slice_sub_le hR ha b
      rw [hg_int] at hpoint
      have hnorm := abs_woodsSaxonCentralDensity_sub_le m hR ha
      rw [woodsSaxonCentralDensity_def, abs_of_pos hm] at hnorm
      gcongr
    _ = _ := by
      dsimp [m, V]
      field_simp
      ring

/-- The mass-normalized Woods–Saxon thickness converges uniformly in the transverse plane
to the hard-sphere thickness as the diffuseness decreases to zero. -/
theorem tendstoUniformly_woodsSaxon_thickness (nuc : Nucleus) {R : ℝ} (hR : 0 < R) :
    TendstoUniformly (fun a : Ioi (0 : ℝ) => (woodsSaxon nuc R a a.property).thickness)
      (hardSphere nuc R hR).thickness (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  let B : ℝ → ℝ := fun a => (3 * nuc.massNumber / (2 * π * R ^ 3)) *
    (2 * √(π * (4 * R * a)) + 8 * a + 24 * a * (R + 4 * a) ^ 2 / R ^ 2)
  have hB : Continuous B := by fun_prop
  have hB0 : B 0 = 0 := by simp [B]
  have ht : Tendsto (fun a : Ioi (0 : ℝ) => B a) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    have hv : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ)))
        (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
    simpa only [hB0, Function.comp_def] using (hB.continuousAt (x := 0)).tendsto.comp hv
  refine TauCeti.tendstoUniformly_of_eventually_norm_sub_le ht (.of_forall fun a b => ?_)
  simpa only [Real.norm_eq_abs] using
    abs_woodsSaxon_thickness_sub_hardSphere_thickness_le nuc hR a.property b

end Nucleus.DensityProfile

end EpsilonEridani.Particles.Nuclei
