/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Interference
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.Reciprocal
import EpsilonEridani.Mathematics.Geometry.Sphere.Profile

/-!
# Invariant coefficient of the soft-real infrared logarithm

At the null endpoint the mixed soft-real angular average is a sum over pairs of charged
legs. Combining two photon denominators by a Feynman parameter reduces the angular integral
to that of one squared denominator. PhyslibAlpha's directional sphere integral evaluates it
as the inverse Minkowski square of the interpolated momentum. Thus the logarithmic
coefficient is invariant under a simultaneous Lorentz transformation, even though the
energy cutoff and the finite soft remainder refer to a particular frame.

The soft-photon pair integral follows Yennie, Frautschi and Suura, Ann. Phys. 13 (1961),
379–452.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Kinematics Lorentz.Vector MeasureTheory Set Metric Function
open scoped Lorentz.Vector InnerProductSpace

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "σ" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))

/-- The angular mean of the inverse squared photon denominator at unit photon energy
is the inverse mass squared of the future timelike momentum. -/
theorem average_inv_sq_minkowskiProduct_ofTimeAndSpatial_one {p : Lorentz.Vector 3}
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
      (by linarith) (sub_pos.mpr har)]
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

/-- The segment between two future timelike leg momenta is future timelike. -/
private theorem norm_spatialPart_lineMap_lt_timeComponent {p q : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hq : ‖q.spatialPart‖ < q.timeComponent)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(AffineMap.lineMap p q t).spatialPart‖ < (AffineMap.lineMap p q t).timeComponent := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [AffineMap.lineMap_apply_module, spatialPart_add, spatialPart_smul, timeComponent_add,
    timeComponent, apply_smul]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht', abs_of_nonneg ht.1]
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hp
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.le ht')
    (mul_lt_mul_of_pos_left hq h)

/-- The averaged pair of null photon denominators is the integral of the inverse square
of the Feynman-interpolated momentum. Both formulas use future timelike external legs. -/
theorem average_inv_mul_minkowskiProduct_ofTimeAndSpatial_one {p q : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hq : ‖q.spatialPart‖ < q.timeComponent) :
    (⨍ n : ↥S²,
      (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ * ⟪q, ofTimeAndSpatial 1 n.val⟫ₘ)⁻¹ ∂σ) =
        ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ 2 * ⟪p, p⟫ₘ + 2 * t * (1 - t) * ⟪p, q⟫ₘ + t ^ 2 * ⟪q, q⟫ₘ)⁻¹ := by
  let f (n : ↥S²) (t : ℝ) :=
    (⟪AffineMap.lineMap p q t, ofTimeAndSpatial 1 n.val⟫ₘ ^ 2)⁻¹
  have hpos (n : ↥S²) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < ⟪AffineMap.lineMap p q t, ofTimeAndSpatial 1 n.val⟫ₘ :=
    minkowskiProduct_ofTimeAndSpatial_one_pos
      (norm_spatialPart_lineMap_lt_timeComponent hp hq ht) (norm_eq_of_mem_sphere n).le
  have hpair (n : ↥S²) :
      (⟪p, ofTimeAndSpatial 1 n.val⟫ₘ * ⟪q, ofTimeAndSpatial 1 n.val⟫ₘ)⁻¹ =
        ∫ t in (0 : ℝ)..1, f n t := by
    have hn := (norm_eq_of_mem_sphere n).le
    rw [← integral_inv_sq_lineMap
      (minkowskiProduct_ofTimeAndSpatial_one_pos hp hn)
      (minkowskiProduct_ofTimeAndSpatial_one_pos hq hn)]
    simp only [f, AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_module,
      map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hc : ContinuousOn (uncurry f) (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀ ?_ fun x hx => pow_ne_zero _ (hpos x.1 x.2 hx.2).ne'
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
      (norm_spatialPart_lineMap_lt_timeComponent hp hq ht))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The soft-real logarithm's null-angle coefficient is a signed sum of invariant
Feynman-parameter integrals, one for each pair of legs. -/
theorem eikonalAngularAverage_one_eq_sum (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent) :
    eikonalAngularAverage L M 1 =
      -(∑ i, ∑ j, (L i).signedCharge * (M j).signedCharge *
        ⟪(L i).momentum, (M j).momentum⟫ₘ *
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ 2 * ⟪(L i).momentum, (L i).momentum⟫ₘ +
              2 * t * (1 - t) * ⟪(L i).momentum, (M j).momentum⟫ₘ +
              t ^ 2 * ⟪(M j).momentum, (M j).momentum⟫ₘ)⁻¹) := by
  let c (i : ι) (j : κ) :=
    (L i).signedCharge * (M j).signedCharge * ⟪(L i).momentum, (M j).momentum⟫ₘ
  let f (i : ι) (j : κ) (n : ↥S²) := c i j *
    (⟪(L i).momentum, ofTimeAndSpatial 1 n.val⟫ₘ *
      ⟪(M j).momentum, ofTimeAndSpatial 1 n.val⟫ₘ)⁻¹
  have hf (i : ι) (j : κ) : Integrable (f i j) σ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    simp only [f, minkowskiProduct_eq_timeComponent_spatialPart,
      timeComponent_ofTimeAndSpatial_eq, spatialPart_ofTimeAndSpatial_eq, mul_one]
    apply continuous_const.mul (Continuous.inv₀ (by fun_prop) ?_)
    intro n
    have hn := (norm_eq_of_mem_sphere n).le
    simpa only [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
      spatialPart_ofTimeAndSpatial_eq, mul_one] using
      mul_ne_zero (minkowskiProduct_ofTimeAndSpatial_one_pos (hL i) hn).ne'
        (minkowskiProduct_ofTimeAndSpatial_one_pos (hM j) hn).ne'
  calc
    _ = ⨍ n : ↥S², -(∑ i, ∑ j, f i j n) ∂σ := by
      simp only [eikonalAngularAverage_def, one_smul, eikonalAngularWeight_eq_sum,
        f, c, minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
        spatialPart_ofTimeAndSpatial_eq, mul_one, div_eq_mul_inv]
    _ = -(∑ i, ∑ j, ⨍ n : ↥S², f i j n ∂σ) := by
      rw [average_fun_neg, average_fun_finsetSum
        (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
      simp_rw [average_fun_finsetSum (fun j _ => hf _ j)]
    _ = _ := by
      simp only [f, average_const_mul, average_inv_mul_minkowskiProduct_ofTimeAndSpatial_one
        (hL _) (hM _), c]

/-- The null-angle coefficient is independent of the cutoff frame. The transformed legs
are required to remain future timelike. -/
theorem eikonalAngularAverage_one_lorentz_invariant
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (Λ : LorentzGroup 3)
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hΛL : ∀ i, ‖(Λ • (L i).momentum).spatialPart‖ < (Λ • (L i).momentum).timeComponent)
    (hΛM : ∀ j, ‖(Λ • (M j).momentum).spatialPart‖ < (Λ • (M j).momentum).timeComponent) :
    eikonalAngularAverage (fun i => { L i with momentum := Λ • (L i).momentum })
      (fun j => { M j with momentum := Λ • (M j).momentum }) 1 =
        eikonalAngularAverage L M 1 := by
  let L' (i : ι) := { L i with momentum := Λ • (L i).momentum }
  let M' (j : κ) := { M j with momentum := Λ • (M j).momentum }
  have h := eikonalAngularAverage_one_eq_sum L' M' hΛL hΛM
  have h' := eikonalAngularAverage_one_eq_sum L M hL hM
  refine h.trans ?_
  rw [h']
  simp only [L', M', ChargedLeg.signedCharge, minkowskiProduct_invariant]

end EpsilonEridani.QFT.Scattering.DIS.Corrections
