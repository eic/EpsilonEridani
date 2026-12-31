/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Regions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import EpsilonEridani.Particles.Parton.PDF.Model
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Moments
import TauCeti.Topology.Algebra.Order.Field

/-!
# Four nuclear modification regions with exact sum rules

A carbon-12 model and an isoscalar reference have a common positive species weighting. Their
shapes on the unit interval are a normalized quadratic and the same quadratic plus a small
shifted Legendre polynomial of degree three. Its three roots delimit shadowing, antishadowing,
and EMC depletion. Its positive value at the right endpoint gives a Fermi rise as the quadratic
reference tends to zero.

The vanishing moments of the shifted Legendre polynomial preserve both the valence numbers and
the momentum sum. The reference moments use `PDF.integral_betaShape`, and the vanishing moments
use `Polynomial.setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt`. The construction gives a
scale-independent model with all species present.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set Filter
open scoped ContDiff Nat Topology
open EpsilonEridani.Polynomial (legendre legendre_three
  legendre_eval_two_mul_sub_one_eq_neg_one_pow_mul_shiftedLegendre
  setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt)

private def speciesWeight : Species LightFlavor → ℝ
  | .quark .u | .quark .d => 13 / 8
  | .gluon => 1 / 4
  | _ => 1 / 8

private lemma speciesWeight_pos (i : Species LightFlavor) : 0 < speciesWeight i := by
  cases i with
  | quark q => cases q <;> norm_num [speciesWeight]
  | antiquark q => cases q <;> norm_num [speciesWeight]
  | gluon => norm_num [speciesWeight]

private def perturbation (x : ℝ) : ℝ :=
  (legendre 3).eval (2 * x - 1)

private lemma perturbation_eq (x : ℝ) :
    perturbation x = (5 * (2 * x - 1) ^ 3 - 3 * (2 * x - 1)) / 2 := by
  simp [perturbation, legendre_three]
  ring

private def shape (t x : ℝ) : ℝ := 3 * (1 - x) ^ 2 + t * perturbation x

private lemma continuous_shape (t : ℝ) : Continuous (shape t) := by
  unfold shape
  simp only [perturbation_eq]
  fun_prop

private lemma shape_pos {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 1000))
    (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < shape t x := by
  by_cases h : x ≤ 9 / 10
  · -- The quadratic dominates the bounded perturbation away from the endpoint.
    have hu : |2 * x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc : |2 * x - 1| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
    have hb : |perturbation x| ≤ 4 := by
      rw [perturbation_eq, abs_div]
      calc
        _ ≤ (|5 * (2 * x - 1) ^ 3| + |3 * (2 * x - 1)|) / |(2 : ℝ)| :=
          div_le_div_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
        _ ≤ _ := by
          simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
    have hq : (1 / 10 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := by
      gcongr
      linarith
    have hterm := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht.1.le
    unfold shape
    linarith [ht.2]
  · -- In the endpoint region the perturbation itself is positive.
    have hu : (4 / 5 : ℝ) < 2 * x - 1 := by linarith
    have hsq : (4 / 5 : ℝ) ^ 2 < (2 * x - 1) ^ 2 := by gcongr
    have hp : 0 < perturbation x := by
      rw [perturbation_eq]
      have hfactor := mul_pos (show 0 < 2 * x - 1 by linarith)
        (show 0 < 5 * (2 * x - 1) ^ 2 - 3 by linarith)
      nlinarith
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos ht.1 hp)

private def regionDensity (t : ℝ) : Pdf (Species LightFlavor) :=
  fun i x _ => (Ioc (0 : ℝ) 1).indicator (fun y => speciesWeight i * shape t y) x

private def carbonModel : NuclearPdf Nucleus.carbon12 (Species LightFlavor) :=
  ofFreeNucleon _ (regionDensity (1 / 1000)) (fun _ _ _ hx => indicator_of_notMem hx _)

private lemma carbonModel_perNucleon :
    carbonModel.perNucleon = regionDensity (1 / 1000) := by
  unfold carbonModel
  exact ofFreeNucleon_perNucleon _ _

private lemma integral_pow_mul_shape (t : ℝ) {k : ℕ} (hk : k < 3) :
    (∫ x in Ioc (0 : ℝ) 1, x ^ k * shape t x) =
      3 * ((k ! * 2 ! : ℝ) / (k + 2 + 1) !) := by
  have hp : (∫ x in Ioc (0 : ℝ) 1, x ^ k * perturbation x) = 0 := by
    calc
      _ = ∫ x in Ioc (0 : ℝ) 1, (-1 : ℝ) ^ 3 *
          (x ^ k * ((Polynomial.shiftedLegendre 3).map (Int.castRingHom ℝ)).eval x) := by
        congr 1
        funext x
        rw [perturbation, legendre_eval_two_mul_sub_one_eq_neg_one_pow_mul_shiftedLegendre]
        ring
      _ = 0 := by
        rw [integral_const_mul, setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt hk, mul_zero]
  have hb : (∫ x in Ioc (0 : ℝ) 1, x ^ k * (1 - x) ^ 2) =
      (k ! * 2 ! : ℝ) / (k + 2 + 1) ! := by
    rw [← integral_Icc_eq_integral_Ioc]
    exact integral_betaShape k 2
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, 3 * (x ^ k * (1 - x) ^ 2) + t * (x ^ k * perturbation x) := by
      congr 1
      funext x
      simp only [shape]
      ring
    _ = _ := by
      rw [integral_add, integral_const_mul, integral_const_mul, hb, hp, mul_zero, add_zero]
      · exact (by fun_prop : Continuous fun x : ℝ => 3 * (x ^ k * (1 - x) ^ 2)).integrableOn_Ioc
      · exact (by simp only [perturbation_eq]; fun_prop :
          Continuous fun x : ℝ => t * (x ^ k * perturbation x)).integrableOn_Ioc

private lemma integrable_regionDensity (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ) :
    Integrable fun x => regionDensity t i x Q2 := by
  have hc : Continuous fun x => speciesWeight i * shape t x :=
    continuous_const.mul (continuous_shape t)
  exact (hc.integrableOn_Ioc (μ := volume)).integrable_indicator measurableSet_Ioc

private lemma integral_regionDensity {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (i : Species LightFlavor) (Q2 : ℝ) {k : ℕ} (hk : k < 3) :
    (∫ x in (0 : ℝ)..a, x ^ k * regionDensity t i x Q2) =
      speciesWeight i * (3 * ((k ! * 2 ! : ℝ) / (k + 2 + 1) !)) := by
  have hf : (fun x => x ^ k * regionDensity t i x Q2) =
      (Ioc (0 : ℝ) 1).indicator (fun x => speciesWeight i * (x ^ k * shape t x)) := by
    funext x
    rw [regionDensity, ← indicator_mul_right _ (fun x : ℝ => x ^ k)]
    congr 1
    funext y
    ring
  rw [hf, intervalIntegral.integral_eq_integral_of_support_subset
      (support_indicator_subset.trans (Ioc_subset_Ioc_right ha)), integral_indicator
      measurableSet_Ioc, integral_const_mul, integral_pow_mul_shape t hk]

private lemma carbonModel_numberSumRule (i : LightFlavor) (Q2 : ℝ) :
    carbonModel.NumberSumRule i Q2
      (speciesWeight (.quark i) - speciesWeight (.antiquark i)) := by
  have hd : valenceDensity carbonModel.perNucleon i Q2 = fun x =>
      regionDensity (1 / 1000) (.quark i) x Q2 - regionDensity (1 / 1000) (.antiquark i) x Q2 := by
    rw [carbonModel_perNucleon]
    exact funext fun x => valenceDensity_apply _ i Q2 x
  have hi (s : Species LightFlavor) :
      IntervalIntegrable (fun x => regionDensity (1 / 1000) s x Q2) volume 0
        Nucleus.carbon12.massNumber := (integrable_regionDensity _ _ _).intervalIntegrable
  rw [numberSumRule_iff, valenceNumber_def, hd, intervalIntegral.integral_sub (hi _) (hi _)]
  have hm (s : Species LightFlavor) :
      (∫ x in (0 : ℝ)..Nucleus.carbon12.massNumber, regionDensity (1 / 1000) s x Q2) =
        speciesWeight s := by
    have h := integral_regionDensity Nucleus.carbon12.one_le_cast_massNumber (1 / 1000) s Q2
      (k := 0) (by decide)
    norm_num [Nat.factorial_succ] at h
    simpa only [Nucleus.carbon12_massNumber, Nat.cast_ofNat] using h
  rw [hm, hm]
  exact ⟨(hi _).sub (hi _), rfl⟩

private lemma sum_integral_mul_regionDensity {a : ℝ} (ha : 1 ≤ a) (t Q2 : ℝ) :
    ∑ i, (∫ x in (0 : ℝ)..a, x * regionDensity t i x Q2) = 1 := by
  have hm (i : Species LightFlavor) :
      (∫ x in (0 : ℝ)..a, x * regionDensity t i x Q2) = speciesWeight i * (1 / 4) := by
    have h := integral_regionDensity ha t i Q2 (k := 1) (by decide)
    norm_num [Nat.factorial_succ] at h
    exact h
  simp_rw [hm]
  rw [Species.sum_univ, LightFlavor.sum_univ, LightFlavor.sum_univ]
  norm_num [speciesWeight]

private lemma carbonModel_sumRules (Q2 : ℝ) :
    carbonModel.NumberSumRule .u Q2 Nucleus.carbon12.upValenceCount ∧
      carbonModel.NumberSumRule .d Q2 Nucleus.carbon12.downValenceCount ∧
      carbonModel.NoOtherNetValence .u .d Q2 ∧ carbonModel.MomentumSumRule Q2 := by
  have hIso := Nucleus.isIsoscalar_carbon12
  have hm : carbonModel.MomentumSumRule Q2 := by
    simpa only [momentumSumRule_iff, carbonModel_perNucleon] using
      sum_integral_mul_regionDensity Nucleus.carbon12.one_le_cast_massNumber (1 / 1000) Q2
  refine ⟨?_, ?_, ?_, hm⟩
  · rw [Nucleus.upValenceCount_of_isIsoscalar _ hIso]
    convert carbonModel_numberSumRule .u Q2 using 1
    norm_num [speciesWeight]
  · rw [Nucleus.downValenceCount_of_isIsoscalar _ hIso]
    convert carbonModel_numberSumRule .d Q2 using 1
    norm_num [speciesWeight]
  · apply (noOtherNetValence_iff ..).2
    intro j hu hd
    cases j with
    | u => exact (hu rfl).elim
    | d => exact (hd rfl).elim
    | s => simpa [speciesWeight] using carbonModel_numberSumRule .s Q2

private lemma modificationRatio_carbonModel (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    carbonModel.modificationRatio (regionDensity 0) i x Q2 =
      1 + (1 / 1000 : ℝ) * perturbation x / (3 * (1 - x) ^ 2) := by
  simp only [modificationRatio_def, carbonModel_perNucleon, regionDensity,
    indicator_of_mem (Ioo_subset_Ioc_self hx), shape, zero_mul, add_zero]
  field_simp [(speciesWeight_pos i).ne', sub_ne_zero.mpr hx.2.ne']

private lemma perturbation_factor (x : ℝ) :
    perturbation x = 20 * (x - (1 - Real.sqrt (3 / 5)) / 2) *
      (x - 1 / 2) * (x - (1 + Real.sqrt (3 / 5)) / 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 5)
  rw [perturbation_eq]
  linear_combination (5 * x - 5 / 2) * hs

private lemma referenceShape_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 3 * (1 - x) ^ 2 :=
  mul_pos (by norm_num) (pow_pos (sub_pos.2 hx.2) _)

private lemma contDiffOn_modificationRatio_carbonModel (i : Species LightFlavor) (Q2 : ℝ) :
    ContDiffOn ℝ ∞ (carbonModel.modificationRatio (regionDensity 0) i · Q2) (Ioo (0 : ℝ) 1) := by
  refine ContDiffOn.congr ?_ (fun x hx => modificationRatio_carbonModel i Q2 hx)
  have hp : ContDiff ℝ ∞ (fun x => (1 / 1000 : ℝ) * perturbation x) := by
    simp only [perturbation_eq]
    fun_prop
  have hb : ContDiff ℝ ∞ (fun x : ℝ => 3 * (1 - x) ^ 2) := by fun_prop
  exact contDiffOn_const.add (hp.contDiffOn.div hb.contDiffOn fun _ hx =>
    (referenceShape_pos hx).ne')

private lemma tendsto_modificationRatio_carbonModel (i : Species LightFlavor) (Q2 : ℝ) :
    Tendsto (carbonModel.modificationRatio (regionDensity 0) i · Q2) (𝓝[<] 1) atTop := by
  have hcont : Continuous fun x => (1 / 3000 : ℝ) * perturbation x := by
    simp only [perturbation_eq]
    fun_prop
  have hp : Tendsto (fun x => (1 / 3000 : ℝ) * perturbation x) (𝓝[<] 1) (𝓝 (1 / 3000)) := by
    have hval : (1 / 3000 : ℝ) * perturbation 1 = 1 / 3000 := by
      norm_num [perturbation_eq]
    have h := (hcont.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Iio 1)
    simpa only [hval] using h.tendsto
  have hi : Tendsto (fun x : ℝ => ((1 - x) ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    (TauCeti.tendsto_inv_pow_sub_nhdsLT_iff (a := (1 : ℝ)) (k := 2)).2 (by decide)
  refine (tendsto_atTop_add_const_left _ 1 (hp.pos_mul_atTop (by norm_num) hi)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  rw [modificationRatio_carbonModel i Q2 hx]
  field_simp [sub_ne_zero.mpr hx.2.ne']
  ring

/-- A nonnegative carbon-12 density and a positive isoscalar reference realize all four
modification regions, with the valence and momentum sum rules satisfied exactly at each scale.
The ratio is smooth on the open unit interval. The three boundaries are
`(1 - √(3/5))/2`, `1/2` and `(1 + √(3/5))/2`. -/
theorem exists_four_regions_with_nuclear_sum_rules :
    ∃ (f : NuclearPdf Nucleus.carbon12 (Species LightFlavor)) (fN : Pdf (Species LightFlavor))
      (a b c : ℝ), 0 < a ∧ a < b ∧ b < c ∧ c < 1 ∧
        (∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) ∧
        ∀ Q2, (∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2) = 1 ∧
          f.NumberSumRule .u Q2 Nucleus.carbon12.upValenceCount ∧
          f.NumberSumRule .d Q2 Nucleus.carbon12.downValenceCount ∧
          f.NoOtherNetValence .u .d Q2 ∧ f.MomentumSumRule Q2 ∧
          ∀ i, (∀ x, 0 ≤ f.perNucleon i x Q2) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < fN i x Q2) ∧
            ContDiffOn ℝ ∞ (f.modificationRatio fN i · Q2) (Ioo (0 : ℝ) 1) ∧
            Shadowing (f.modificationRatio fN i · Q2) a ∧
            Antishadowing (f.modificationRatio fN i · Q2) a b ∧
            EMCDepletion (f.modificationRatio fN i · Q2) b c ∧
            FermiRise (f.modificationRatio fN i · Q2) c := by
  let a := (1 - Real.sqrt (3 / 5)) / 2
  let c := (1 + Real.sqrt (3 / 5)) / 2
  have hs : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hs' : Real.sqrt (3 / 5) < 1 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < 1 / 2 := by dsimp [a]; linarith
  have hbc : (1 / 2 : ℝ) < c := by dsimp [c]; linarith
  have hc : c < 1 := by dsimp [c]; linarith
  refine ⟨carbonModel, regionDensity 0, a, 1 / 2, c, ha, hab, hbc, hc,
    fun _ _ _ hx => indicator_of_notMem hx _, fun Q2 => ?_⟩
  obtain ⟨hu, hd, hother, hm⟩ := carbonModel_sumRules Q2
  refine ⟨sum_integral_mul_regionDensity le_rfl 0 Q2, hu, hd, hother, hm, fun i => ?_⟩
  have hsub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : perturbation x < 0) :
      carbonModel.modificationRatio (regionDensity 0) i x Q2 < 1 := by
    rw [modificationRatio_carbonModel i Q2 hx]
    linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 / 1000) h)
      (referenceShape_pos hx)]
  have hadd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : 0 < perturbation x) :
      1 < carbonModel.modificationRatio (regionDensity 0) i x Q2 := by
    rw [modificationRatio_carbonModel i Q2 hx]
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 1000) h) (referenceShape_pos hx)]
  rw [shadowing_iff, antishadowing_iff, emcDepletion_iff, fermiRise_iff]
  refine ⟨fun x => ?_, fun x hx => ?_, contDiffOn_modificationRatio_carbonModel i Q2,
    fun x hx => ?_, fun x hx => ?_, ⟨hc, fun x hx => ?_⟩,
    ⟨hc, fun x hx => ?_, tendsto_modificationRatio_carbonModel i Q2⟩⟩
  · simp only [carbonModel_perNucleon, regionDensity]
    exact indicator_apply_nonneg fun hx =>
      (mul_pos (speciesWeight_pos i) (shape_pos (by norm_num) hx)).le
  · simp only [regionDensity, indicator_of_mem (Ioo_subset_Ioc_self hx), shape, zero_mul, add_zero]
    exact mul_pos (speciesWeight_pos i) (referenceShape_pos hx)
  · apply hsub ⟨hx.1, by linarith [hx.2]⟩
    rw [perturbation_factor]
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.2 hx.2))
        (sub_neg.2 (hx.2.trans hab))) (sub_neg.2 (hx.2.trans (hab.trans hbc)))
  · apply hadd ⟨ha.trans hx.1, by linarith [hx.2]⟩
    rw [perturbation_factor]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.2 hx.1)) (sub_neg.2 hx.2))
      (sub_neg.2 (hx.2.trans hbc))
  · apply hsub ⟨by linarith [hx.1], hx.2.trans hc⟩
    rw [perturbation_factor]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) (sub_pos.2 (hab.trans hx.1))) (sub_pos.2 hx.1))
      (sub_neg.2 hx.2)
  · apply hadd ⟨by linarith [hx.1], hx.2⟩
    rw [perturbation_factor]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.2 ((hab.trans hbc).trans hx.1)))
      (sub_pos.2 (hbc.trans hx.1))) (sub_pos.2 hx.1)

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
