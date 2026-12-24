/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Geometry.Sphere.Profile
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.Reciprocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Angular averages of reciprocal Minkowski products

PhyslibAlpha's directional two-sphere integral evaluates the squared reciprocal for a timelike
vector in either time cone. A Feynman parameter reduces the product of two reciprocals for timelike
vectors in the same cone to the squared case. The soft-photon pair integral follows Yennie,
Frautschi and Suura, Ann. Phys. 13 (1961), 379–452.
-/

public section
noncomputable section

namespace EpsilonEridani

open Lorentz.Vector MeasureTheory Set Metric Function
open scoped Lorentz.Vector InnerProductSpace Interval

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "σ" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))

/-- The angular mean of the inverse squared photon denominator at unit photon energy
is the inverse mass squared of the future timelike momentum. -/
private theorem average_inv_sq_of_future {p : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < p.timeComponent) :
    (⨍ n : ↥S², (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ ^ 2)⁻¹ ∂σ) =
      ⟪p, p⟫ₘ⁻¹ := by
  let a := p.timeComponent
  let z := p.spatialPart
  let r := ‖z‖
  have har : r < a := hp
  have hself : ⟪p, p⟫ₘ = a ^ 2 - r ^ 2 :=
    minkowskiProduct_self_eq_sq_sub p
  have hdot (n : ↥S²) : ⟪p, ofTimeAndSpatial 1 n.val⟫ₘ = a - ⟪z, n.val⟫_ℝ := by
    simp [minkowskiProduct_eq_timeComponent_spatialPart, a, z]
  simp_rw [hdot, hself]
  by_cases hz : z = 0
  · have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
    simp [hz, r, average_const]
  have hr : 0 < r := norm_pos_iff.mpr hz
  let f (s : ℝ) := ((a - min s r) ^ 2)⁻¹
  have hf : Continuous f := by
    apply Continuous.inv₀ (by fun_prop)
    intro s
    exact pow_ne_zero _ (sub_pos.mpr ((min_le_right s r).trans_lt har)).ne'
  have hmean :
      (⨍ n : ↥S², ((a - ⟪z, n.val⟫_ℝ) ^ 2)⁻¹ ∂σ) =
        ⨍ n : ↥S², f ⟪z, n.val⟫_ℝ ∂σ := by
    congr 1 with n
    have hn : ‖n.val‖ = 1 := norm_eq_of_mem_sphere n
    have h : ⟪z, n.val⟫_ℝ ≤ r := by
      simpa only [hn, mul_one] using real_inner_le_norm z n.val
    simp only [f, min_eq_left h]
  have hint : (∫ s in (-r)..r, f s) = (2 * r) * ((a + r) * (a - r))⁻¹ := by
    have h := intervalIntegral.mul_integral_comp_mul_add (f := f) (a := 0) (b := 1) (2 * r) (-r)
    have hright : 2 * r * 1 + -r = r := by ring
    simp only [mul_zero, zero_add, hright] at h
    rw [← h, ← integral_inv_sq_lineMap (a := a + r) (b := a - r)
      (notMem_uIcc_of_lt (by linarith) (sub_pos.mpr har))]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : 2 * r * t + -r ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ht.2)]
    simp only [f, min_eq_left ht', AffineMap.lineMap_apply_ring]
    ring_nf
  have hnorm : ‖z‖ = r := rfl
  rw [hmean, average_inner_toSphere_three hf hz, hnorm, hint, smul_eq_mul]
  have hfactor : (a + r) * (a - r) = a ^ 2 - r ^ 2 := by ring
  rw [hfactor]
  field_simp [hr.ne']

/-- The angular mean of the inverse squared photon denominator at unit photon energy
is the inverse mass squared for a timelike momentum in either time cone. -/
theorem average_inv_sq_minkowskiProduct_ofTimeAndSpatial_one {p : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < |p.timeComponent|) :
    (⨍ n : ↥S², (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ ^ 2)⁻¹ ∂σ) =
      ⟪p, p⟫ₘ⁻¹ := by
  rcases le_or_gt 0 p.timeComponent with h | h
  · rw [abs_of_nonneg h] at hp
    exact average_inv_sq_of_future hp
  · rw [abs_of_neg h] at hp
    have hneg : ‖(-p).spatialPart‖ < (-p).timeComponent := by
      simpa only [spatialPart_neg, norm_neg, timeComponent_neg] using hp
    simpa only [map_neg, _root_.neg_apply, neg_sq, neg_neg] using
      average_inv_sq_of_future hneg

/-- The averaged pair of null photon denominators is the integral of the inverse Minkowski
square of the Feynman-interpolated momentum. Positive mutual Minkowski product puts the
two timelike momenta in the same time cone, future or past. -/
theorem average_inv_mul_minkowskiProduct_ofTimeAndSpatial_one {p q : Lorentz.Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ) (hpq : 0 < ⟪p, q⟫ₘ) :
    (⨍ n : ↥S²,
      (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ * ⟪q, ofTimeAndSpatial 1 n.val⟫ₘ)⁻¹ ∂σ) =
        ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ 2 * ⟪p, p⟫ₘ + 2 * t * (1 - t) * ⟪p, q⟫ₘ + t ^ 2 * ⟪q, q⟫ₘ)⁻¹ := by
  let f (n : ↥S²) (t : ℝ) :=
    (⟪AffineMap.lineMap p q t, ofTimeAndSpatial 1 n.val⟫ₘ ^ 2)⁻¹
  have hne (n : ↥S²) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ⟪AffineMap.lineMap p q t, ofTimeAndSpatial 1 n.val⟫ₘ ≠ 0 :=
    minkowskiProduct_ofTimeAndSpatial_one_ne_zero
      (norm_spatialPart_lineMap_lt_abs_timeComponent hp hq hpq ht) (norm_eq_of_mem_sphere n).le
  have hpair (n : ↥S²) :
      (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ * ⟪q, ofTimeAndSpatial 1 n.val⟫ₘ)⁻¹ =
        ∫ t in (0 : ℝ)..1, f n t := by
    let k := ofTimeAndSpatial 1 n.val
    have hmap (t : ℝ) :
        AffineMap.lineMap ⟪p, k⟫ₘ ⟪q, k⟫ₘ t = ⟪AffineMap.lineMap p q t, k⟫ₘ := by
      simp only [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_module,
        map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hzero : (0 : ℝ) ∉ [[⟪p, k⟫ₘ, ⟪q, k⟫ₘ]] := by
      rw [← segment_eq_uIcc, segment_eq_image_lineMap]
      rintro ⟨t, ht, he⟩
      exact hne n t ht ((hmap t).symm.trans he)
    simpa only [hmap, f, k] using (integral_inv_sq_lineMap hzero).symm
  have hc : ContinuousOn (uncurry f) (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀ ?_ fun x hx => pow_ne_zero _ (hne x.1 x.2 hx.2)
    simp only [AffineMap.lineMap_apply_module,
      minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
      spatialPart_ofTimeAndSpatial_eq, mul_one, spatialPart_add, spatialPart_smul,
      timeComponent_add,
      timeComponent, apply_smul]
    fun_prop
  have hf : Integrable (uncurry f) (Measure.prod σ (volume.restrict (Icc 0 1))) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using
      hc.integrableOn_compact (μ := Measure.prod σ volume) (isCompact_univ.prod isCompact_Icc)
  simp_rw [hpair, average_eq, intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc, smul_eq_mul]
  rw [integral_integral_swap hf, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hmass :
      ⟪AffineMap.lineMap p q t, AffineMap.lineMap p q t⟫ₘ =
        (1 - t) ^ 2 * ⟪p, p⟫ₘ + 2 * t * (1 - t) * ⟪p, q⟫ₘ + t ^ 2 * ⟪q, q⟫ₘ := by
    simp only [AffineMap.lineMap_apply_module, minkowskiProduct_add_self,
      map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  simpa only [average_eq, smul_eq_mul, f, hmass] using
    (average_inv_sq_minkowskiProduct_ofTimeAndSpatial_one
      (norm_spatialPart_lineMap_lt_abs_timeComponent hp hq hpq ht))

end EpsilonEridani
