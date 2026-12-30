/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.Thickness
import EpsilonEridani.Mathematics.SpecialFunctions.SigmoidExtensions
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions
import EpsilonEridani.SpaceAndTime.Space.SliceExtensions
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Sharp-surface limit of the Woods–Saxon thickness

For a fixed positive half-density radius and fixed mass number, the thickness of the
Woods–Saxon profile converges uniformly to the hard-sphere thickness as the diffuseness
vanishes. The error bound includes the change in density normalization and is valid
even on lines tangent to the hard sphere.

R. D. Woods and D. S. Saxon introduced the radial form `1 / (1 + exp ((r - R) / a))`
for the optical potential in *Diffuse Surface Optical Model for Nucleon-Nuclei Scattering*,
Phys. Rev. 95 (1954), 577. See `EpsilonEridani.Particles.Nuclei.Density.Basic` for the density
convention and its normalization to the mass number.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei

open MeasureTheory Real Set Filter Topology

private lemma radial_shell_weight_le {R a r : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hr : 0 ≤ r) :
    r ^ 2 * exp (-(|r - R| / a)) ≤
      (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) := by
  have hx : 0 ≤ (4 * a)⁻¹ * |r - R| := by positivity
  have hr' : r ≤ (R + 4 * a) * exp ((4 * a)⁻¹ * |r - R|) := calc
    r ≤ R + |r - R| := by linarith [le_abs_self (r - R)]
    _ ≤ (R + 4 * a) * (1 + (4 * a)⁻¹ * |r - R|) := by
      have h : (4 * a) * ((4 * a)⁻¹ * |r - R|) = |r - R| := by field_simp
      nlinarith [mul_nonneg hR hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [add_comm 1]; exact add_one_le_exp _) (by positivity)
  calc
    _ ≤ ((R + 4 * a) * exp ((4 * a)⁻¹ * |r - R|)) ^ 2 *
        exp (-(|r - R| / a)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' _) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← exp_add]
      congr 2
      field_simp
      ring

private lemma integral_radial_shell_error_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    (hrad : IntegrableOn (fun r : ℝ => r ^ 2 *
      |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r|) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      4 * a * (R + 4 * a) ^ 2 := by
  have hdom : Integrable (fun r : ℝ => exp (-((2 * a)⁻¹ * |r - R|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < (2 * a)⁻¹)).comp_sub_right R
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) := by
      refine setIntegral_mono_on hrad (hdom.const_mul _).integrableOn measurableSet_Ioi ?_
      intro r hr
      exact (mul_le_mul_of_nonneg_left (abs_sigmoid_sub_indicator_le R a r) (sq_nonneg r)).trans
        (radial_shell_weight_le hR ha hr.le)
    _ ≤ ∫ r : ℝ, (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
      setIntegral_le_integral (hdom.const_mul _) (ae_of_all _ fun _ => by positivity)
    _ = _ := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun r : ℝ => exp (-((2 * a)⁻¹ * |r|))) R,
        TauCeti.integral_exp_neg_mul_abs (by positivity), div_inv_eq_mul]
      ring

/-- The spatial L¹ error between the unit Woods–Saxon profile and the indicator of the
closed ball of radius `R` is bounded by `16 * π * a * (R + 4 * a) ^ 2`. -/
lemma integral_abs_woodsSaxonDensity_sub_indicator_closedBall_le {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 < a) :
    ∫ x : Space, |woodsSaxonDensity 1 R a ‖x‖ -
        (Metric.closedBall 0 R).indicator (fun _ => 1) x| ≤
      16 * π * a * (R + 4 * a) ^ 2 := by
  let f : Space → ℝ := fun x => woodsSaxonDensity 1 R a ‖x‖
  let g : Space → ℝ := (Metric.closedBall 0 R).indicator fun _ => 1
  let e : ℝ → ℝ := fun r => |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r|
  have hf : Integrable f := integrable_woodsSaxonDensity_norm 1 R ha
  have hg : Integrable g :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have he (x : Space) : |f x - g x| = e ‖x‖ := by
    by_cases hx : ‖x‖ ≤ R <;>
      simp [f, g, e, woodsSaxonDensity_def, hx, Metric.mem_closedBall]
  have hrad : IntegrableOn (fun r : ℝ => r ^ 2 * e r) (Ioi 0) := by
    have h := (hf.sub hg).norm
    simp_rw [Pi.sub_apply, Real.norm_eq_abs, he] at h
    simpa [Space.finrank_eq_dim, smul_eq_mul] using
      (integrable_fun_norm_addHaar (μ := (volume : Measure Space)) (f := e)).1 h
  change ∫ x, |f x - g x| ≤ _
  simp_rw [he]
  calc
    _ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * e r := by
      rw [integral_fun_norm_addHaar volume e, Space.finrank_eq_dim,
        Space.volume_metricBall_three_real]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, smul_eq_mul]
      ring
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left (integral_radial_shell_error_le hR ha hrad)
        (show 0 ≤ 4 * π by positivity)]

/-- The unit Woods–Saxon normalization integral differs from the volume of the ball of radius
`R` by at most the spatial L¹ error bound. -/
lemma abs_woodsSaxonUnitDensityIntegral_sub_ballVolume_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    |woodsSaxonUnitDensityIntegral R a - 4 / 3 * π * R ^ 3| ≤
      16 * π * a * (R + 4 * a) ^ 2 := by
  let g : Space → ℝ := (Metric.closedBall 0 R).indicator fun _ => 1
  have hg : Integrable g :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hg_int : ∫ x, g x = 4 / 3 * π * R ^ 3 := by
    dsimp only [g]
    rw [integral_indicator_const _ measurableSet_closedBall,
      Space.volume_real_closedBall_three _ hR, smul_eq_mul, mul_one]
  rw [woodsSaxonUnitDensityIntegral_def, ← hg_int,
    ← integral_sub (integrable_woodsSaxonDensity_norm 1 R ha) hg]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_woodsSaxonDensity_sub_indicator_closedBall_le hR ha)

private lemma chord_distance_sq_le {R b z : ℝ} (hR : 0 ≤ R) (hz : 0 ≤ z) :
    (z - √(R ^ 2 - b ^ 2)) ^ 2 ≤
      |√(z ^ 2 + b ^ 2) - R| * (2 * R + |√(z ^ 2 + b ^ 2) - R|) := by
  let r := √(z ^ 2 + b ^ 2)
  let c := √(R ^ 2 - b ^ 2)
  have hr : r ^ 2 = z ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have hsum : r + R ≤ 2 * R + |r - R| := by linarith [le_abs_self (r - R)]
  have hs : |r ^ 2 - R ^ 2| = |r - R| * (r + R) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg _) hR), mul_comm]
  have hchord : (z - c) ^ 2 ≤ |r ^ 2 - R ^ 2| := by
    have h := Real.abs_sqrt_sub_sqrt_le (z ^ 2) (R ^ 2 - b ^ 2)
    rw [sqrt_sq hz, show z ^ 2 - (R ^ 2 - b ^ 2) = r ^ 2 - R ^ 2 by rw [hr]; ring] at h
    simpa only [sq_abs] using (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mp h
  rw [hs] at hchord
  exact hchord.trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))

private lemma shell_exp_le_chord_exp {R b z a : ℝ} (hR : 0 < R) (ha : 0 < a) (hz : 0 ≤ z) :
    exp (-(|√(z ^ 2 + b ^ 2) - R| / a)) ≤
      exp (-(4 * R * a)⁻¹ * (z - √(R ^ 2 - b ^ 2)) ^ 2) +
      exp (-((2 * a)⁻¹ * |z - √(R ^ 2 - b ^ 2)|)) := by
  -- Near the surface the radial distance controls a square of the chord distance.
  -- Farther away it controls the chord distance itself.
  let d := |√(z ^ 2 + b ^ 2) - R|
  let t := z - √(R ^ 2 - b ^ 2)
  have ht := chord_distance_sq_le (b := b) hR.le hz
  have hd : 0 ≤ d := abs_nonneg _
  rcases le_or_gt d (2 * R) with h | h
  · have hsq : t ^ 2 ≤ 4 * R * d := ht.trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr h)])
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    have hdiv := (div_le_div_iff_of_pos_right (show 0 < 4 * R * a by positivity)).mpr hsq
    calc
      -(d / a) = -(4 * R * d / (4 * R * a)) := by field_simp
      _ ≤ -(t ^ 2 / (4 * R * a)) := neg_le_neg hdiv
      _ = -(4 * R * a)⁻¹ * t ^ 2 := by rw [div_eq_inv_mul, neg_mul]
  · have hsq : t ^ 2 ≤ (2 * d) ^ 2 := ht.trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr h.le)])
    have habs : |t| ≤ 2 * d := (abs_le_of_sq_le_sq hsq (by positivity))
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    have hdiv := (div_le_div_iff_of_pos_right (show 0 < 2 * a by positivity)).mpr habs
    calc
      -(d / a) = -(2 * d / (2 * a)) := by field_simp
      _ ≤ -(|t| / (2 * a)) := neg_le_neg hdiv
      _ = _ := by rw [div_eq_inv_mul]

private lemma integral_abs_shell_slice_le {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∫ z : ℝ, |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)| ≤
      2 * √(π * (4 * R * a)) + 8 * a := by
  let c := √(R ^ 2 - b ^ 2)
  let f : ℝ → ℝ := fun z => |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)|
  let G : ℝ → ℝ := fun z => exp (-(4 * R * a)⁻¹ * z ^ 2)
  let E : ℝ → ℝ := fun z => exp (-((2 * a)⁻¹ * |z|))
  have hG : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  have hE : Integrable E := TauCeti.integrable_exp_neg_mul_abs (by positivity)
  have hdom : Integrable fun z => G (z - c) + E (z - c) := by
    simpa only [Pi.add_apply] using (hG.add hE).comp_sub_right c
  have hle (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : f z ≤ G (z - c) + E (z - c) :=
    (abs_sigmoid_sub_indicator_le _ _ _).trans (shell_exp_le_chord_exp hR ha hz.le)
  have hf : IntegrableOn f (Ioi 0) := by
    refine hdom.integrableOn.mono' ?_ ?_
    · have hi : Measurable ((Iic R).indicator (fun _ => (1 : ℝ))) :=
        measurable_const.indicator measurableSet_Iic
      have hrad : Measurable fun z : ℝ => √(z ^ 2 + b ^ 2) := by fun_prop
      have hs : Measurable fun z : ℝ => sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) :=
        continuous_sigmoid.measurable.comp ((measurable_const.sub hrad).div_const a)
      simpa only [f, Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
        (hs.sub (hi.comp hrad)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [norm_of_nonneg (abs_nonneg _)]
      exact hle z hz
  have heven : (fun z : ℝ => f |z|) = f := by
    funext z
    simp [f, sq_abs]
  calc
    _ = 2 * ∫ z in Ioi (0 : ℝ), f z := by rw [← integral_comp_abs, heven]
    _ ≤ 2 * ∫ z : ℝ, (G (z - c) + E (z - c)) := by
      gcongr
      exact (setIntegral_mono_on hf hdom.integrableOn measurableSet_Ioi hle).trans
        (setIntegral_le_integral hdom (ae_of_all _ fun z => by dsimp [G, E]; positivity))
    _ = _ := by
      have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (G + E) c
      rw [Pi.add_def] at hshift
      rw [hshift, integral_add hG hE]
      simp only [G, E, integral_gaussian, TauCeti.integral_exp_neg_mul_abs (by positivity :
        0 < (2 * a)⁻¹), div_inv_eq_mul]
      ring

/-- The Woods–Saxon central density approaches the density of the uniform ball at fixed mass,
with the displayed bound in the diffuseness. -/
lemma abs_woodsSaxonCentralDensity_sub_le (m : ℝ) (hm : 0 ≤ m) {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a) :
    |woodsSaxonCentralDensity m R a - m / (4 / 3 * π * R ^ 3)| ≤
      (2 * m / (4 / 3 * π * R ^ 3)) * (16 * π * a * (R + 4 * a) ^ 2) /
        (4 / 3 * π * R ^ 3) := by
  let V := 4 / 3 * π * R ^ 3
  let U := woodsSaxonUnitDensityIntegral R a
  have hV : 0 < V := by dsimp [V]; positivity
  have hU : 0 < U := woodsSaxonUnitDensityIntegral_pos R ha
  have hw : m / U ≤ 2 * m / V := by
    simpa only [woodsSaxonCentralDensity_def] using woodsSaxonCentralDensity_le m hm hR ha
  have he := abs_woodsSaxonUnitDensityIntegral_sub_ballVolume_le hR.le ha
  rw [woodsSaxonCentralDensity_def]
  calc
    |m / U - m / V| = m / U * |U - V| / V := by
      have h : m / U - m / V = -(m / U * (U - V) / V) := by
        field_simp
        ring
      rw [h, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg hm hU.le), abs_of_pos hV]
    _ ≤ _ := by gcongr

namespace Nucleus.DensityProfile

private lemma woodsSaxon_density_slice_eq_mul (nuc : Nucleus) {R a : ℝ}
    (ha : 0 < a) (b : Space 2) (z : ℝ) :
    (woodsSaxon nuc R a ha).density ((Space.slice 2).symm (z, b)) =
      woodsSaxonCentralDensity nuc.massNumber R a *
        woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖ := by
  rw [woodsSaxon_density_apply, woodsSaxonDensity_eq_mul]

private lemma hardSphere_density_slice_eq_mul_indicator (nuc : Nucleus) {R : ℝ}
    (hR : 0 < R) (b : Space 2) (z : ℝ) :
    (hardSphere nuc R hR).density ((Space.slice 2).symm (z, b)) =
      (nuc.massNumber / (4 / 3 * π * R ^ 3)) *
        (Metric.closedBall 0 R).indicator (fun _ => 1) ((Space.slice 2).symm (z, b)) := by
  rw [hardSphere_density_apply]
  have h := congrFun (hardSphereDensity_norm_eq_indicator nuc.massNumber R)
    ((Space.slice 2).symm (z, b))
  rw [h, ← indicator_const_mul, mul_one,
    show 3 * (nuc.massNumber : ℝ) / (4 * π * R ^ 3) =
      nuc.massNumber / (4 / 3 * π * R ^ 3) by ring]

private lemma abs_integral_woodsSaxonDensity_slice_sub_le (nuc : Nucleus) {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a) (b : Space 2) :
    |(∫ z : ℝ, woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖) -
      ∫ z : ℝ, (Metric.closedBall 0 R).indicator (fun _ => 1) ((Space.slice 2).symm (z, b))| ≤
      2 * √(π * (4 * R * a)) + 8 * a := by
  let f : ℝ → ℝ := fun z => woodsSaxonDensity 1 R a ‖(Space.slice 2).symm (z, b)‖
  let g : ℝ → ℝ := fun z => (Metric.closedBall 0 R).indicator (fun _ => 1)
    ((Space.slice 2).symm (z, b))
  have hf : Integrable f := by
    have H := (woodsSaxon nuc R a ha).integrable_density_slice_symm
      (woodsSaxon_density_le_of_norm_le nuc R a ha) b
    simp_rw [woodsSaxon_density_slice_eq_mul] at H
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (woodsSaxonCentralDensity_pos nuc.cast_massNumber_pos R ha).ne') f).mp H
  have hg : Integrable g := by
    have H := (hardSphere nuc R hR).integrable_density_slice_symm
      (hardSphere_density_le_of_norm_le nuc R hR) b
    simp_rw [hardSphere_density_slice_eq_mul_indicator] at H
    have hm : 0 < (nuc.massNumber : ℝ) := nuc.cast_massNumber_pos
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (div_ne_zero hm.ne' (by positivity))) g).mp H
  change |(∫ z, f z) - ∫ z, g z| ≤ _
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  have h (z : ℝ) : g z =
      (Iic R).indicator (fun _ => 1) ‖(Space.slice 2).symm (z, b)‖ := by
    by_cases hz : ‖(Space.slice 2).symm (z, b)‖ ≤ R <;> simp [g, hz, Metric.mem_closedBall]
  simpa only [f, h, woodsSaxonDensity_def, one_mul, Space.norm_slice_symm_eq, Real.norm_eq_abs,
    sq_abs] using integral_abs_shell_slice_le (b := ‖b‖) hR ha

/-- At fixed mass number and positive half-density radius, the Woods–Saxon thickness differs
from the hard-sphere thickness by at most the displayed bound. The first two terms inside the
parentheses bound the error from smoothing the edge. The last bounds the error from normalizing
the density. The estimate holds at every impact parameter. -/
theorem abs_woodsSaxon_thickness_sub_hardSphere_le (nuc : Nucleus) {R a : ℝ}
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
    simpa only [one_mul] using integral_indicator_closedBall_slice_symm 2 hR.le b 1
  have hc : 0 ≤ 2 * c := by dsimp [c]; positivity
  have hc' : 2 * c ≤ 2 * R := by
    gcongr
    exact sqrt_le_left hR.le |>.2 (by linarith [sq_nonneg ‖b‖])
  have hw : m / U ≤ 2 * m / V := by
    simpa only [woodsSaxonCentralDensity_def] using woodsSaxonCentralDensity_le m hm.le hR ha
  -- Subtract the two thicknesses at the same normalization first, then bound the correction
  -- from changing the normalization using the hard-sphere chord length.
  simp_rw [thickness_def, woodsSaxon_density_slice_eq_mul,
    hardSphere_density_slice_eq_mul_indicator, woodsSaxonCentralDensity_def, integral_const_mul]
  change |m / U * (∫ z, f z) - m / V * (∫ z, g z)| ≤ _
  have hsplit :
      m / U * (∫ z, f z) - m / V * (∫ z, g z) =
        m / U * ((∫ z, f z) - ∫ z, g z) + (m / U - m / V) * (∫ z, g z) := by ring
  rw [hsplit, hg_int]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hm.le hU.le), abs_of_nonneg hc]
  calc
    _ ≤ (2 * m / V) * (2 * √(π * (4 * R * a)) + 8 * a) +
        ((2 * m / V) * (16 * π * a * (R + 4 * a) ^ 2) / V) * (2 * R) := by
      have hpoint : |(∫ z, f z) - ∫ z, g z| ≤ 2 * √(π * (4 * R * a)) + 8 * a :=
        abs_integral_woodsSaxonDensity_slice_sub_le nuc hR ha b
      rw [hg_int] at hpoint
      have hnorm := abs_woodsSaxonCentralDensity_sub_le m hm.le hR ha
      rw [woodsSaxonCentralDensity_def] at hnorm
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
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with a ha b
  rw [dist_comm, Real.dist_eq]
  exact (abs_woodsSaxon_thickness_sub_hardSphere_le nuc hR a.property b).trans_lt ha

end Nucleus.DensityProfile

end EpsilonEridani.Particles.Nuclei
