/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.EuclideanSpaceExtensions
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# The solid-angle measure in spherical coordinates

The unit vector of `EuclideanSpace ℝ (Fin 3)` with polar angle `θ` from the third axis and azimuth
`φ` from the first axis is `(sin θ cos φ, sin θ sin φ, cos θ)`. In these coordinates the
solid-angle measure `volume.toSphere` on the unit sphere is `sin θ dθ dφ` on
`(0, π) × (-π, π)`.

## Main definitions

* `sphericalDirection θ φ`: the unit vector with polar angle `θ` and azimuth `φ`.

## Main results

* `lintegral_toSphere_eq_setLIntegral_sphericalDirection`: an integral over the unit sphere is an
  integral over the two angles with weight `sin θ`.
* `toSphere_eq_map_sphericalDirection`: the same statement as an equality of measures.
* `lintegral_eq_setLIntegral_sphericalDirection`: an integral over `EuclideanSpace ℝ (Fin 3)` is an
  integral over the radius and the two angles with weight `r² sin θ`.

## References

The proofs combine two formal results:

* `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`, the factorization of Lebesgue measure
  into a radial integral and an integral against `volume.toSphere`, which determines the measure on
  the sphere from integrals over space;
* Mathlib's change of variables to plane polar coordinates, `lintegral_comp_polarCoord_symm`,
  applied once in the plane of the first two axes and once in the half-planes of fixed azimuth.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory Metric Set Real
open scoped ENNReal

local notation "E³" => EuclideanSpace ℝ (Fin 3)

/-- The unit vector `(sin θ cos φ, sin θ sin φ, cos θ)` with polar angle `θ` from the third axis
and azimuth `φ`. -/
def sphericalDirection (θ φ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[sin θ * cos φ, sin θ * sin φ, cos θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [norm_eq_abs, sq_abs, Fin.sum_univ_three, Matrix.cons_val]
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ⟩

/-- The Cartesian components of `sphericalDirection θ φ`. -/
@[simp]
theorem coe_sphericalDirection (θ φ : ℝ) :
    (sphericalDirection θ φ : EuclideanSpace ℝ (Fin 3)) =
      !₂[sin θ * cos φ, sin θ * sin φ, cos θ] := (rfl)

/-- The unit vector depends continuously on the two angles. -/
@[fun_prop]
theorem continuous_sphericalDirection :
    Continuous fun p : ℝ × ℝ => sphericalDirection p.1 p.2 := by
  unfold sphericalDirection
  fun_prop

/-- The unit vector depends measurably on the two angles. -/
@[fun_prop]
theorem measurable_sphericalDirection :
    Measurable fun p : ℝ × ℝ => sphericalDirection p.1 p.2 :=
  continuous_sphericalDirection.measurable

/-- Integration over Euclidean three-space in spherical coordinates, obtained from plane polar
coordinates about the third axis followed by plane polar coordinates in each half-plane of fixed
azimuth. -/
private theorem lintegral_eq_lintegral_azimuth_lintegral {f : E³ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ φ in Ioo (-π) π, ∫⁻ s in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal s.1 * (ENNReal.ofReal (s.1 * sin s.2) *
        f (s.1 • (sphericalDirection s.2 φ : E³))) := by
  let h (φ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal p.2 * f !₂[p.2 * cos φ, p.2 * sin φ, p.1]
  have hh : Measurable (Function.uncurry h) := by fun_prop
  have hplane (w : ℝ) : ∫⁻ q : ℝ × ℝ, f !₂[q.1, q.2, w] =
      ∫⁻ φ in Ioo (-π) π, ∫⁻ ρ, h φ (w, ρ) := by
    rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
      setLIntegral_prod_symm _ (by simp only [polarCoord_symm_apply]; fun_prop)]
    refine lintegral_congr fun φ => ?_
    -- the factor `ofReal ρ` vanishes for `ρ ≤ 0`
    refine setLIntegral_eq_lintegral_of_ae_restrict_compl_eq_zero (f := fun ρ => h φ (w, ρ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with ρ hρ
    simp [h, ENNReal.ofReal_of_nonpos (not_lt.1 hρ)]
  rw [lintegral_euclideanSpace_fin_three hf.aemeasurable]
  simp_rw [hplane]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun φ => ?_
  rw [← lintegral_prod (fun p : ℝ × ℝ => h φ p) (by fun_prop), ← Measure.volume_eq_prod,
    ← lintegral_comp_polarCoord_symm, polarCoord_target]
  refine lintegral_congr fun s => ?_
  simp only [polarCoord_symm_apply, h, coe_sphericalDirection, smul_eq_mul]
  congr 3
  ext i
  fin_cases i <;> simp [mul_assoc]

/-- The radial weight `r² dr` gives the unit interval the mass `1 / 3`. -/
private theorem lintegral_sq_mul_indicator_Ioo :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (Ioo (0 : ℝ) 1).indicator 1 r =
      ENNReal.ofReal (1 / 3) := by
  have hind (r : Ioi (0 : ℝ)) : (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) r =
      (Iio (⟨1, one_pos⟩ : Ioi (0 : ℝ))).indicator 1 r := by
    simp [indicator_apply, ← Subtype.coe_lt_coe, mem_Ioi.1 r.property]
  rw [← TauCeti.lintegral_volumeIoiPow 2]
  simp only [hind]
  rw [lintegral_indicator_one measurableSet_Iio, Measure.volumeIoiPow_apply_Iio]
  norm_num

/-- The integral of a function over the unit sphere of Euclidean three-space against the
solid-angle measure is its integral over the polar angle `θ ∈ (0, π)` and the azimuth
`φ ∈ (-π, π)` with weight `sin θ`. -/
theorem lintegral_toSphere_eq_setLIntegral_sphericalDirection
    {F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫⁻ p in Ioo 0 π ×ˢ Ioo (-π) π,
        ENNReal.ofReal (sin p.1) * F (sphericalDirection p.1 p.2) := by
  obtain ⟨G, hG, rfl⟩ : ∃ G : E³ → ℝ≥0∞, Measurable G ∧ G ∘ Subtype.val = F :=
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).exists_measurable_extend hF
      fun _ => inferInstance
  -- Integrate `R ‖x‖ G (x / ‖x‖)` over space, with `R` the indicator of `(0, 1)`, in both ways.
  let R : ℝ → ℝ≥0∞ := (Ioo 0 1).indicator 1
  have hR : Measurable R := measurable_one.indicator measurableSet_Ioo
  let C : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * R r
  have hsmul {r : ℝ} (hr : 0 < r) (u : sphere (0 : E³) 1) :
      R ‖r • (u : E³)‖ * G (‖r • (u : E³)‖⁻¹ • r • (u : E³)) = R r * G u := by
    rw [TauCeti.norm_smul_of_mem_sphere hr.le u, inv_smul_smul₀ hr.ne']
  have hf : Measurable fun x : E³ => R ‖x‖ * G (‖x‖⁻¹ • x) := by fun_prop
  have hradial : ∫⁻ x : E³, R ‖x‖ * G (‖x‖⁻¹ • x) = C *
      ∫⁻ u : sphere (0 : E³) 1, G u ∂volume.toSphere := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf,
      ← lintegral_const_mul _ (f := fun u : sphere (0 : E³) 1 => G u) (by fun_prop)]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [hsmul hr u, finrank_euclideanSpace_fin, Nat.reduceSub, mul_assoc]
  have hangles : ∫⁻ x : E³, R ‖x‖ * G (‖x‖⁻¹ • x) = C * ∫⁻ p in Ioo 0 π ×ˢ Ioo (-π) π,
      ENNReal.ofReal (sin p.1) * G (sphericalDirection p.1 p.2) := by
    rw [lintegral_eq_lintegral_azimuth_lintegral hf, Measure.volume_eq_prod,
      setLIntegral_prod_symm _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun φ => ?_
    -- the factor `ofReal (sin θ)` vanishes for `θ ∈ (-π, 0]`
    have hsub : Ioo 0 π ⊆ Ioo (-π) π := Ioo_subset_Ioo_left (by linarith [pi_pos])
    have hsin : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (sin θ) * G (sphericalDirection θ φ) =
        ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) * G (sphericalDirection θ φ) := by
      rw [← setLIntegral_eq_lintegral_of_ae_restrict_compl_eq_zero (s := Ioo 0 π),
        Measure.restrict_restrict_of_subset hsub]
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl,
        ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioo)] with θ hθ hθ'
      have hle : θ ≤ 0 := not_lt.1 fun h => hθ ⟨h, hθ'.2⟩
      simp [ENNReal.ofReal_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hle hθ'.1.le)]
    rw [← hsin, ← Measure.prod_restrict, ← lintegral_prod_mul (by fun_prop) (by fun_prop),
      Measure.prod_restrict]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun s hs => ?_
    have hs1 : 0 < s.1 := hs.1
    simp only [hsmul hs1, ENNReal.ofReal_mul hs1.le, pow_two]
    ring
  have hC : C = ENNReal.ofReal (1 / 3) := lintegral_sq_mul_indicator_Ioo
  exact (ENNReal.mul_right_inj (by simp [hC]) (by simp [hC])).1 (hradial.symm.trans hangles)

/-- The solid-angle measure on the unit sphere of Euclidean three-space is `sin θ dθ dφ` on
`(0, π) × (-π, π)`, transported by `sphericalDirection`. -/
theorem toSphere_eq_map_sphericalDirection :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ((volume.restrict (Ioo 0 π ×ˢ Ioo (-π) π)).withDensity
        fun p => ENNReal.ofReal (sin p.1)).map fun p => sphericalDirection p.1 p.2 := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_toSphere_eq_setLIntegral_sphericalDirection hF,
    lintegral_map hF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop)]
  simp only [Pi.mul_apply]

/-- **Integration over Euclidean three-space in spherical coordinates**: the integral of `f` is its
integral over the radius `r ∈ (0, ∞)`, the polar angle `θ ∈ (0, π)` and the azimuth `φ ∈ (-π, π)`
with weight `r² sin θ`. -/
theorem lintegral_eq_setLIntegral_sphericalDirection {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 π ×ˢ Ioo (-π) π,
      ENNReal.ofReal (p.1 ^ 2 * sin p.2.1) *
        f (p.1 • (sphericalDirection p.2.1 p.2.2 : EuclideanSpace ℝ (Fin 3))) := by
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf,
    lintegral_lintegral_swap (by fun_prop), Measure.volume_eq_prod,
    setLIntegral_prod _ (by fun_prop)]
  refine lintegral_congr fun r => ?_
  rw [lintegral_toSphere_eq_setLIntegral_sphericalDirection (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rw [finrank_euclideanSpace_fin, ENNReal.ofReal_mul (sq_nonneg r)]
  ring

end EpsilonEridani
