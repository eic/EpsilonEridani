/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.HaarToSphere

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

/-- Lebesgue measure on Euclidean three-space as an iterated integral, first over the plane of the
first two coordinates. -/
private theorem lintegral_euclideanSpace_three {f : E³ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ w : ℝ, ∫⁻ q : ℝ × ℝ, f !₂[q.1, q.2, w] := by
  have e := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
        (PiLp.volume_preserving_ofLp (Fin 3)))
  have hg : Measurable fun y : ℝ × ℝ × ℝ => f !₂[y.2.1, y.2.2, y.1] := by fun_prop
  rw [← lintegral_prod (fun y : ℝ × ℝ × ℝ => f !₂[y.2.1, y.2.2, y.1]) hg.aemeasurable,
    ← e.lintegral_comp hg]
  refine lintegral_congr fun x => congrArg f ?_
  ext i
  fin_cases i <;> rfl

/-- A factor `ofReal (g x)` restricts an integral to any set outside which `g` is nonpositive. -/
private theorem setLIntegral_ofReal_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) {g : α → ℝ}
    (hg : ∀ x ∈ t \ s, g x ≤ 0) (f : α → ℝ≥0∞) :
    ∫⁻ x in t, ENNReal.ofReal (g x) * f x ∂μ = ∫⁻ x in s, ENNReal.ofReal (g x) * f x ∂μ := by
  rw [← lintegral_indicator ht, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, indicator_of_mem (hst hxs)]
  · by_cases hxt : x ∈ t
    · rw [indicator_of_notMem hxs, indicator_of_mem hxt, ENNReal.ofReal_of_nonpos (hg x ⟨hxt, hxs⟩),
        zero_mul]
    · rw [indicator_of_notMem hxs, indicator_of_notMem hxt]

/-- Integration over Euclidean three-space in spherical coordinates, obtained from plane polar
coordinates about the third axis followed by plane polar coordinates in each half-plane of fixed
azimuth. -/
private theorem lintegral_eq_lintegral_sphericalDirection {f : E³ → ℝ≥0∞} (hf : Measurable f) :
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
    simpa [h] using (setLIntegral_ofReal_mul_eq (μ := volume) (g := fun ρ : ℝ => ρ)
      measurableSet_Ioi MeasurableSet.univ (subset_univ (Ioi 0)) (by simp)
      fun ρ => f !₂[ρ * cos φ, ρ * sin φ, w]).symm
  rw [lintegral_euclideanSpace_three hf]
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

/-- The radial weight `r² dr` of the unit interval is nonzero and finite. -/
private theorem radialMass_ne_zero_and_ne_top :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (Ioo (0 : ℝ) 1).indicator 1 r) ≠ 0 ∧
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (Ioo (0 : ℝ) 1).indicator 1 r) ≠ ⊤ := by
  have heq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (Ioo (0 : ℝ) 1).indicator 1 r =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · simp [hr, mem_Ioi.2 hr.1]
    · simp [hr]
  rw [heq]
  constructor
  · rw [← pos_iff_ne_zero, setLIntegral_pos_iff (by fun_prop)]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        (Function.support fun r : ℝ => ENNReal.ofReal (r ^ 2)) ∩ Ioo 0 1 := fun r hr =>
      ⟨by simpa using hr.1.ne', hr⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · have hle : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 :=
      setLIntegral_mono measurable_const fun r hr =>
        ENNReal.ofReal_le_one.2 (pow_le_one₀ hr.1.le hr.2.le)
    exact (hle.trans_lt (by simp)).ne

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
    rw [lintegral_eq_lintegral_sphericalDirection hf, Measure.volume_eq_prod,
      setLIntegral_prod_symm _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun φ => ?_
    rw [← setLIntegral_ofReal_mul_eq (g := sin) measurableSet_Ioo measurableSet_Ioo
        (Ioo_subset_Ioo_left (by linarith [pi_pos]))
        (fun θ hθ => sin_nonpos_of_nonpos_of_neg_pi_le
          (not_lt.1 fun h => hθ.2 ⟨h, hθ.1.2⟩) hθ.1.1.le),
      ← Measure.prod_restrict, ← lintegral_prod_mul (by fun_prop) (by fun_prop),
      Measure.prod_restrict]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun s hs => ?_
    have hs1 : 0 < s.1 := hs.1
    simp only [hsmul hs1, ENNReal.ofReal_mul hs1.le, pow_two]
    ring
  obtain ⟨hC0, hCtop⟩ := radialMass_ne_zero_and_ne_top
  exact (ENNReal.mul_right_inj hC0 hCtop).1 (hradial.symm.trans hangles)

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

end EpsilonEridani
