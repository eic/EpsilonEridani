/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Regions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Bound
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Moments
import EpsilonEridani.Particles.Parton.PDF.Model

/-!
# Four nuclear modification regions with exact sum rules

The nuclear model and the free isoscalar reference have a common positive species weighting.
The reference shape on the unit interval is a normalized quadratic. The nuclear shape adds a
small multiple of `P₃(2x - 1)` to that quadratic. The three roots of the perturbation delimit
shadowing, antishadowing, and EMC depletion. Its positive value at the right endpoint gives a
Fermi rise as the quadratic reference tends to zero.

The vanishing moments of the shifted Legendre polynomial preserve both the valence numbers and
the momentum sum. The reference moments use `PDF.integral_betaShape`, and the perturbation uses
`Polynomial.abs_eval_legendre_two_mul_sub_one_le_one` and
`Polynomial.setIntegral_Ioc_pow_mul_legendre_two_mul_sub_one_of_lt`. The construction gives a
scale-independent model with all species present for any isoscalar nucleus, including carbon-12.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set Filter
open scoped ContDiff Nat Topology
open EpsilonEridani.Polynomial (legendre legendre_three
  abs_eval_legendre_two_mul_sub_one_le_one setIntegral_Ioc_pow_mul_legendre_two_mul_sub_one_of_lt)

variable {nuc : Nucleus}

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
    have hb : |perturbation x| ≤ 1 :=
      abs_eval_legendre_two_mul_sub_one_le_one 3 (Ioc_subset_Icc_self hx)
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

private lemma regionDensity_apply (t : ℝ) (i : Species LightFlavor) (x Q2 : ℝ) :
    regionDensity t i x Q2 = (Ioc (0 : ℝ) 1).indicator (fun y => speciesWeight i * shape t y) x :=
  rfl

private lemma regionDensity_of_mem (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : regionDensity t i x Q2 = speciesWeight i * shape t x := by
  rw [regionDensity_apply, indicator_of_mem hx]

private lemma regionDensity_of_notMem (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ) {x : ℝ}
    (hx : x ∉ Ioc (0 : ℝ) 1) : regionDensity t i x Q2 = 0 := by
  rw [regionDensity_apply, indicator_of_notMem hx]

private def fourRegionModel (nuc : Nucleus) : NuclearPdf nuc (Species LightFlavor) :=
  ofFreeNucleon nuc (regionDensity (1 / 1000)) (fun i _ Q2 hx => regionDensity_of_notMem _ i Q2 hx)

private lemma fourRegionModel_perNucleon :
    (fourRegionModel nuc).perNucleon = regionDensity (1 / 1000) := by
  unfold fourRegionModel
  exact ofFreeNucleon_perNucleon _ _

private lemma integral_pow_mul_shape (t : ℝ) {k : ℕ} (hk : k < 3) :
    (∫ x in Ioc (0 : ℝ) 1, x ^ k * shape t x) =
      3 * ((k ! * 2 ! : ℝ) / (k + 2 + 1) !) := by
  have hp : (∫ x in Ioc (0 : ℝ) 1, x ^ k * perturbation x) = 0 := by
    simpa only [perturbation] using setIntegral_Ioc_pow_mul_legendre_two_mul_sub_one_of_lt hk
  have hb : (∫ x in Ioc (0 : ℝ) 1, x ^ k * (1 - x) ^ 2) =
      (k ! * 2 ! : ℝ) / (k + 2 + 1) ! := by
    rw [← integral_Icc_eq_integral_Ioc]
    simpa only [betaShape] using integral_betaShape k 2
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

private lemma integrable_pow_mul_regionDensity (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ)
    (k : ℕ) : Integrable fun x => x ^ k * regionDensity t i x Q2 := by
  have hc : Continuous fun x => x ^ k * (speciesWeight i * shape t x) :=
    (continuous_id.pow k).mul (continuous_const.mul (continuous_shape t))
  simpa only [regionDensity_apply, ← indicator_mul_right _ (fun x : ℝ => x ^ k)] using
    (hc.integrableOn_Ioc (μ := volume)).integrable_indicator measurableSet_Ioc

private lemma integrable_regionDensity (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ) :
    Integrable fun x => regionDensity t i x Q2 := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_regionDensity t i Q2 0

private lemma integral_regionDensity {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (i : Species LightFlavor) (Q2 : ℝ) {k : ℕ} (hk : k < 3) :
    (∫ x in (0 : ℝ)..a, x ^ k * regionDensity t i x Q2) =
      speciesWeight i * (3 * ((k ! * 2 ! : ℝ) / (k + 2 + 1) !)) := by
  simp_rw [regionDensity_apply]
  rw [integral_mul_indicator_Ioc_zero_one ha]
  simp_rw [mul_left_comm (_ ^ k) (speciesWeight i), integral_const_mul,
    integral_pow_mul_shape t hk]

private lemma integral_regionDensity_zero {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (i : Species LightFlavor) (Q2 : ℝ) :
    (∫ x in (0 : ℝ)..a, regionDensity t i x Q2) = speciesWeight i := by
  have hm := integral_regionDensity ha t i Q2 (k := 0) (by decide)
  norm_num [Nat.factorial_succ] at hm
  exact hm

private lemma valenceNumber_regionDensity (t : ℝ) (i : LightFlavor) (Q2 : ℝ) :
    PDF.valenceNumber (regionDensity t) i Q2 =
      speciesWeight (.quark i) - speciesWeight (.antiquark i) := by
  rw [PDF.valenceNumber_def]
  simp_rw [mellinMoment_eq_intervalIntegral, pow_zero, one_mul, integral_regionDensity_zero le_rfl]

private lemma fourRegionModel_numberSumRule (i : LightFlavor) (Q2 : ℝ) :
    (fourRegionModel nuc).NumberSumRule i Q2
      (speciesWeight (.quark i) - speciesWeight (.antiquark i)) := by
  have hint (s : Species LightFlavor) :
      IntervalIntegrable (fun x => (fourRegionModel nuc).perNucleon s x Q2) volume 0
        nuc.massNumber := by
    rw [fourRegionModel_perNucleon]
    exact (integrable_regionDensity _ _ _).intervalIntegrable
  have hm (s : Species LightFlavor) :
      (∫ x in (0 : ℝ)..nuc.massNumber, (fourRegionModel nuc).perNucleon s x Q2) =
        speciesWeight s := by
    rw [fourRegionModel_perNucleon, integral_regionDensity_zero nuc.one_le_cast_massNumber]
  exact NumberSumRule.of_integral_eq (hint _) (hint _) (hm (.quark i)) (hm (.antiquark i))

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

private lemma fourRegionModel_sumRules (hIso : nuc.IsIsoscalar) (Q2 : ℝ) :
    (fourRegionModel nuc).NumberSumRule .u Q2 nuc.upValenceCount ∧
      (fourRegionModel nuc).NumberSumRule .d Q2 nuc.downValenceCount ∧
      (fourRegionModel nuc).NoOtherNetValence .u .d Q2 ∧
      (fourRegionModel nuc).MomentumSumRule Q2 := by
  have hm : (fourRegionModel nuc).MomentumSumRule Q2 := by
    simpa only [momentumSumRule_iff, fourRegionModel_perNucleon] using
      sum_integral_mul_regionDensity nuc.one_le_cast_massNumber (1 / 1000) Q2
  refine ⟨?_, ?_, ?_, hm⟩
  · rw [Nucleus.upValenceCount_of_isIsoscalar _ hIso]
    convert fourRegionModel_numberSumRule (nuc := nuc) .u Q2 using 1
    norm_num [speciesWeight]
  · rw [Nucleus.downValenceCount_of_isIsoscalar _ hIso]
    convert fourRegionModel_numberSumRule (nuc := nuc) .d Q2 using 1
    norm_num [speciesWeight]
  · apply (noOtherNetValence_iff ..).2
    intro j hu hd
    cases j with
    | u => exact (hu rfl).elim
    | d => exact (hd rfl).elim
    | s => simpa [speciesWeight] using (fourRegionModel_numberSumRule (nuc := nuc) .s Q2)

private lemma modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (fourRegionModel nuc).modificationRatio (regionDensity 0) i x Q2 =
      1 + (1 / 1000 : ℝ) * perturbation x / (3 * (1 - x) ^ 2) := by
  simp only [modificationRatio_def, fourRegionModel_perNucleon,
    regionDensity_of_mem _ _ _ (Ioo_subset_Ioc_self hx), shape, zero_mul, add_zero]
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

private lemma modificationRatio_fourRegionModel_lt_one (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : perturbation x < 0) :
    (fourRegionModel nuc).modificationRatio (regionDensity 0) i x Q2 < 1 :=
  (lt_one_iff_of_eq_one_add_div (modificationRatio_fourRegionModel i Q2 hx)
    (referenceShape_pos hx)).2 (mul_neg_of_pos_of_neg (by norm_num) hp)

private lemma one_lt_modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : 0 < perturbation x) :
    1 < (fourRegionModel nuc).modificationRatio (regionDensity 0) i x Q2 :=
  (one_lt_iff_of_eq_one_add_div (modificationRatio_fourRegionModel i Q2 hx)
    (referenceShape_pos hx)).2 (mul_pos (by norm_num) hp)

private lemma contDiffOn_modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ) :
    ContDiffOn ℝ ∞ ((fourRegionModel nuc).modificationRatio (regionDensity 0) i · Q2)
      (Ioo (0 : ℝ) 1) := by
  refine ContDiffOn.congr ?_ (fun x hx => modificationRatio_fourRegionModel i Q2 hx)
  have hp : ContDiff ℝ ∞ (fun x => (1 / 1000 : ℝ) * perturbation x) := by
    simp only [perturbation_eq]
    fun_prop
  have hb : ContDiff ℝ ∞ (fun x : ℝ => 3 * (1 - x) ^ 2) := by fun_prop
  exact contDiffOn_const.add (hp.contDiffOn.div hb.contDiffOn fun _ hx =>
    (referenceShape_pos hx).ne')

private lemma tendsto_modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ) :
    Tendsto ((fourRegionModel nuc).modificationRatio (regionDensity 0) i · Q2) (𝓝[<] 1) atTop := by
  apply tendsto_atTop_of_eq_one_add_div_mul_sub_pow
    (fun _ hx => modificationRatio_fourRegionModel i Q2 hx)
  · simp only [perturbation_eq]
    fun_prop
  · norm_num [perturbation_eq]
  · norm_num
  · decide

private lemma perturbation_neg_of_lt {x : ℝ} (hx : x < (1 - Real.sqrt (3 / 5)) / 2)
    (hab : (1 - Real.sqrt (3 / 5)) / 2 < 1 / 2)
    (hbc : (1 / 2 : ℝ) < (1 + Real.sqrt (3 / 5)) / 2) : perturbation x < 0 := by
  rw [perturbation_factor]
  have hleft := sub_neg.mpr hx
  have hmiddle := sub_neg.mpr (hx.trans hab)
  have hright := sub_neg.mpr (hx.trans (hab.trans hbc))
  have hfirst := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 20) hleft
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hfirst hmiddle) hright

private lemma perturbation_pos_of_left_lt_of_lt_half {x : ℝ}
    (hx : x ∈ Ioo ((1 - Real.sqrt (3 / 5)) / 2) (1 / 2))
    (hbc : (1 / 2 : ℝ) < (1 + Real.sqrt (3 / 5)) / 2) : 0 < perturbation x := by
  rw [perturbation_factor]
  have hleft := sub_pos.mpr hx.1
  have hmiddle := sub_neg.mpr hx.2
  have hright := sub_neg.mpr (hx.2.trans hbc)
  have hfirst := mul_pos (by norm_num : (0 : ℝ) < 20) hleft
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hfirst hmiddle) hright

private lemma perturbation_neg_of_half_lt_of_lt_right {x : ℝ}
    (hx : x ∈ Ioo (1 / 2) ((1 + Real.sqrt (3 / 5)) / 2))
    (hab : (1 - Real.sqrt (3 / 5)) / 2 < 1 / 2) : perturbation x < 0 := by
  rw [perturbation_factor]
  have hleft := sub_pos.mpr (hab.trans hx.1)
  have hmiddle := sub_pos.mpr hx.1
  have hright := sub_neg.mpr hx.2
  have hfirst := mul_pos (by norm_num : (0 : ℝ) < 20) hleft
  exact mul_neg_of_pos_of_neg (mul_pos hfirst hmiddle) hright

private lemma perturbation_pos_of_right_lt {x : ℝ} (hx : (1 + Real.sqrt (3 / 5)) / 2 < x)
    (hab : (1 - Real.sqrt (3 / 5)) / 2 < 1 / 2)
    (hbc : (1 / 2 : ℝ) < (1 + Real.sqrt (3 / 5)) / 2) : 0 < perturbation x := by
  rw [perturbation_factor]
  have hleft := sub_pos.mpr (hab.trans (hbc.trans hx))
  have hmiddle := sub_pos.mpr (hbc.trans hx)
  have hright := sub_pos.mpr hx
  positivity

/-- For any isoscalar nucleus, including carbon-12, a nonnegative nuclear density satisfies
the valence and momentum sum rules at every scale. The reference is supported on `(0, 1]` and
positive on `(0, 1)`, with equal up and down quark densities and equal up and down antiquark
densities. It has up and down valence numbers `3/2`, zero strange valence and unit total momentum.
Each reference density is integrable on `(0, 1]`, and the species momentum integrands are
integrable on `(0, 1]` for the reference and `(0, A]` for the nucleus. For every species and
scale the ratio is smooth on `(0, 1)` and exhibits all four modification regions, with
boundaries `(1 - √(3/5))/2`, `1/2` and `(1 + √(3/5))/2`. -/
theorem exists_momentumSumRule_shadowing_antishadowing_emcDepletion_fermiRise_of_isIsoscalar
    (nuc : Nucleus) (hIso : nuc.IsIsoscalar) :
    let a := (1 - Real.sqrt (3 / 5)) / 2
    let c := (1 + Real.sqrt (3 / 5)) / 2
    ∃ (f : NuclearPdf nuc (Species LightFlavor)) (fN : Pdf (Species LightFlavor)),
      (0 < a ∧ a < 1 / 2 ∧ 1 / 2 < c ∧ c < 1) ∧
      (∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) ∧
      (∀ x Q2, fN (.quark .u) x Q2 = fN (.quark .d) x Q2 ∧
        fN (.antiquark .u) x Q2 = fN (.antiquark .d) x Q2) ∧
      ∀ Q2, (∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2) = 1 ∧
        PDF.valenceNumber fN .u Q2 = 3 / 2 ∧ PDF.valenceNumber fN .d Q2 = 3 / 2 ∧
        PDF.valenceNumber fN .s Q2 = 0 ∧
        f.NumberSumRule .u Q2 nuc.upValenceCount ∧
        f.NumberSumRule .d Q2 nuc.downValenceCount ∧
        f.NoOtherNetValence .u .d Q2 ∧ f.MomentumSumRule Q2 ∧
        ∀ i, (∀ x, 0 ≤ f.perNucleon i x Q2) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < fN i x Q2) ∧
          IntervalIntegrable (fun x => fN i x Q2) volume 0 1 ∧
          IntervalIntegrable (fun x => x * fN i x Q2) volume 0 1 ∧
          IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0 nuc.massNumber ∧
          ContDiffOn ℝ ∞ (f.modificationRatio fN i · Q2) (Ioo (0 : ℝ) 1) ∧
          Shadowing (f.modificationRatio fN i · Q2) a ∧
          Antishadowing (f.modificationRatio fN i · Q2) a (1 / 2) ∧
          EMCDepletion (f.modificationRatio fN i · Q2) (1 / 2) c ∧
          FermiRise (f.modificationRatio fN i · Q2) c := by
  intro a c
  have hs : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hs' : Real.sqrt (3 / 5) < 1 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < 1 / 2 := by dsimp [a]; linarith
  have hbc : (1 / 2 : ℝ) < c := by dsimp [c]; linarith
  have hc : c < 1 := by dsimp [c]; linarith
  refine ⟨fourRegionModel nuc, regionDensity 0, ⟨ha, hab, hbc, hc⟩,
    fun i _ Q2 hx => regionDensity_of_notMem 0 i Q2 hx,
    fun x Q2 => by simp only [regionDensity_apply, speciesWeight, and_self],
    fun Q2 => ?_⟩
  obtain ⟨hu, hd, hother, hm⟩ := fourRegionModel_sumRules hIso Q2
  have href : PDF.valenceNumber (regionDensity 0) .u Q2 = 3 / 2 ∧
      PDF.valenceNumber (regionDensity 0) .d Q2 = 3 / 2 ∧
      PDF.valenceNumber (regionDensity 0) .s Q2 = 0 := by
    norm_num [valenceNumber_regionDensity, speciesWeight]
  refine ⟨sum_integral_mul_regionDensity le_rfl 0 Q2, href.1, href.2.1, href.2.2,
    hu, hd, hother, hm, fun i => ?_⟩
  rw [shadowing_iff, antishadowing_iff, emcDepletion_iff, fermiRise_iff]
  refine ⟨fun x => ?_, fun x hx => ?_, (integrable_regionDensity 0 i Q2).intervalIntegrable,
    ?_, ?_, contDiffOn_modificationRatio_fourRegionModel i Q2,
    fun x hx => ?_, fun x hx => ?_, ⟨hc, fun x hx => ?_⟩,
    ⟨hc, fun x hx => ?_, tendsto_modificationRatio_fourRegionModel i Q2⟩⟩
  · simp only [fourRegionModel_perNucleon, regionDensity_apply]
    exact indicator_apply_nonneg fun hx =>
      (mul_pos (speciesWeight_pos i) (shape_pos (by norm_num) hx)).le
  · rw [regionDensity_of_mem _ _ _ (Ioo_subset_Ioc_self hx), shape, zero_mul, add_zero]
    exact mul_pos (speciesWeight_pos i) (referenceShape_pos hx)
  · simpa only [pow_one] using (integrable_pow_mul_regionDensity 0 i Q2 1).intervalIntegrable
      (a := 0) (b := 1)
  · rw [fourRegionModel_perNucleon]
    simpa only [pow_one] using
      (integrable_pow_mul_regionDensity (1 / 1000) i Q2 1).intervalIntegrable
        (a := 0) (b := (nuc.massNumber : ℝ))
  · exact modificationRatio_fourRegionModel_lt_one i Q2
      ⟨hx.1, hx.2.trans (hab.trans (hbc.trans hc))⟩ (perturbation_neg_of_lt hx.2 hab hbc)
  · exact one_lt_modificationRatio_fourRegionModel i Q2
      ⟨ha.trans hx.1, hx.2.trans (hbc.trans hc)⟩ (perturbation_pos_of_left_lt_of_lt_half hx hbc)
  · exact modificationRatio_fourRegionModel_lt_one i Q2
      ⟨ha.trans (hab.trans hx.1), hx.2.trans hc⟩ (perturbation_neg_of_half_lt_of_lt_right hx hab)
  · exact one_lt_modificationRatio_fourRegionModel i Q2
      ⟨ha.trans (hab.trans (hbc.trans hx.1)), hx.2⟩ (perturbation_pos_of_right_lt hx.1 hab hbc)

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
