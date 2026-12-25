/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Geometry.Sphere.ProfileExtensions
public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.Reciprocal
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.FeynmanParameter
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
private theorem average_inv_sq_of_norm_lt_timeComponent {p : Lorentz.Vector 3}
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
  have hpole : a ∉ Icc (-r) r := fun hs => har.not_ge hs.2
  have hf : ContinuousOn (fun s : ℝ => ((a - s) ^ 2)⁻¹) (Icc (-r) r) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
    exact pow_ne_zero _ (sub_pos.mpr (hs.2.trans_lt har)).ne'
  rw [average_inner_toSphere_three hf hz, smul_eq_mul]
  -- Express the radius from the sphere-average formula using the local abbreviation.
  change (2 * r)⁻¹ * (∫ s in (-r)..r, ((a - s) ^ 2)⁻¹) = (a ^ 2 - r ^ 2)⁻¹
  rw [integral_inv_sq_sub (by simpa only [uIcc_of_le (neg_le_self hr.le)] using hpole)]
  have hfactor : a ^ 2 - r ^ 2 = (a + r) * (a - r) := by ring
  rw [hfactor, sub_neg_eq_add]
  field_simp [hr.ne', (sub_pos.mpr har).ne', (by linarith : 0 < a + r).ne']
  ring

/-- The angular mean of the inverse squared photon denominator at unit photon energy
is the inverse mass squared for a timelike momentum in either time cone. -/
theorem average_inv_sq_minkowskiProduct_ofTimeAndSpatial_one {p : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < |p.timeComponent|) :
    (⨍ n : ↥S², (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ ^ 2)⁻¹ ∂σ) =
      ⟪p, p⟫ₘ⁻¹ := by
  rcases norm_spatialPart_lt_timeComponent_or_neg hp with hp | hp
  · exact average_inv_sq_of_norm_lt_timeComponent hp
  · simpa only [map_neg, _root_.neg_apply, neg_sq, neg_neg] using
      average_inv_sq_of_norm_lt_timeComponent hp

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
    exact inv_mul_minkowskiProduct_eq_integral (hne n)
  have hc : ContinuousOn (uncurry f) (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀ ?_ fun x hx => pow_ne_zero _ (hne x.1 x.2 hx.2)
    apply Continuous.continuousOn
    fun_prop
  have hf : Integrable (uncurry f) (Measure.prod σ (volume.restrict (Icc 0 1))) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using
      hc.integrableOn_compact (μ := Measure.prod σ volume) (isCompact_univ.prod isCompact_Icc)
  simp_rw [hpair, average_eq, intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc, smul_eq_mul]
  rw [integral_integral_swap hf, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simpa only [average_eq, smul_eq_mul, f, minkowskiProduct_lineMap_self] using
    (average_inv_sq_minkowskiProduct_ofTimeAndSpatial_one
      (norm_spatialPart_lineMap_lt_abs_timeComponent hp hq hpq ht))

end EpsilonEridani
