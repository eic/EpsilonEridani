/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Regions
public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Bound
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Moments
import EpsilonEridani.Mathematics.Topology.Algebra.Order.Field
import EpsilonEridani.Particles.Parton.PDF.Model
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Four nuclear modification regions with exact sum rules

The nuclear model and the free isoscalar reference have a common positive species weighting
for the gluon and the up, down, and strange quarks and antiquarks. The nuclear shape adds a
small multiple of `P₃(2x - 1)` to the normalized quadratic reference, following the alternating
cubic ratio in `NuclearPdf.exists_shadowing_antishadowing_emcDepletion_fermiRise`. The cubic's
three roots delimit shadowing, antishadowing, and EMC depletion. Its positive value at the
right endpoint gives a Fermi rise as the quadratic reference tends to zero from above, by
`Filter.Tendsto.div_mul_sub_pow_nhdsLT_atTop`.

The vanishing low moments preserve the valence numbers and momentum sum, as in
`QFT.Lattice.Moments.mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`.
`fourRegionModel_sumRules` gives the nuclear sum rules for an isoscalar nucleus, including
carbon-12. `fourRegionModel_regions` gives the four intervals and
`contDiffOn_modificationRatio_fourRegionModel` gives smoothness on `(0, 1)`.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set Filter
open scoped ContDiff Topology
open EpsilonEridani.Polynomial (legendre
  abs_eval_legendre_two_mul_sub_one_le_one eval_legendre_three_two_mul_sub_one_signs
  setIntegral_Ioc_pow_mul_legendre_two_mul_sub_one_of_lt)

variable {nuc : Nucleus}

/-- The species weights of the four-region example, shared by the nuclear density and its
free isoscalar reference. -/
def fourRegionSpeciesWeight : Species LightFlavor → ℝ
  | .quark .u | .quark .d => 13 / 8
  | .gluon => 1 / 4
  | _ => 1 / 8

/-- The up-quark weight in the four-region example. -/
@[simp] lemma fourRegionSpeciesWeight_quark_u :
    fourRegionSpeciesWeight (.quark .u) = 13 / 8 := by
  simp only [fourRegionSpeciesWeight]

/-- The down-quark weight in the four-region example. -/
@[simp] lemma fourRegionSpeciesWeight_quark_d :
    fourRegionSpeciesWeight (.quark .d) = 13 / 8 := by
  simp only [fourRegionSpeciesWeight]

/-- The strange-quark weight in the four-region example. -/
@[simp] lemma fourRegionSpeciesWeight_quark_s :
    fourRegionSpeciesWeight (.quark .s) = 1 / 8 := by
  simp only [fourRegionSpeciesWeight]

/-- All antiquarks have the same weight in the four-region example. -/
@[simp] lemma fourRegionSpeciesWeight_antiquark (i : LightFlavor) :
    fourRegionSpeciesWeight (.antiquark i) = 1 / 8 := by
  simp only [fourRegionSpeciesWeight]

/-- The gluon weight in the four-region example. -/
@[simp] lemma fourRegionSpeciesWeight_gluon : fourRegionSpeciesWeight .gluon = 1 / 4 := by
  simp only [fourRegionSpeciesWeight]

private lemma fourRegionSpeciesWeight_pos (i : Species LightFlavor) :
    0 < fourRegionSpeciesWeight i := by
  cases i with
  | quark q => cases q <;> norm_num [fourRegionSpeciesWeight]
  | antiquark q => cases q <;> norm_num [fourRegionSpeciesWeight]
  | gluon => norm_num [fourRegionSpeciesWeight]

private def perturbation (x : ℝ) : ℝ :=
  (legendre 3).eval (2 * x - 1)

private lemma contDiff_perturbation : ContDiff ℝ ∞ perturbation := by
  have haffine : ContDiff ℝ ∞ (fun x : ℝ => 2 * x - 1) := by fun_prop
  unfold perturbation
  simpa only [Function.comp_def, _root_.Polynomial.coe_aeval_eq_eval] using
    ((_root_.Polynomial.contDiff_aeval (𝕜 := ℝ) (legendre 3) ∞).comp haffine)

private def shape (t x : ℝ) : ℝ := 3 * (1 - x) ^ 2 + t * perturbation x

private lemma continuous_shape (t : ℝ) : Continuous (shape t) := by
  unfold shape
  exact (by fun_prop : Continuous fun x : ℝ => 3 * (1 - x) ^ 2).add
    (continuous_const.mul contDiff_perturbation.continuous)

private lemma shape_pos {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 1000))
    (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < shape t x := by
  by_cases h : x ≤ 9 / 10
  · -- The quadratic dominates the bounded perturbation away from the endpoint.
    have hb : |perturbation x| ≤ 1 := by
      simpa only [perturbation] using
        abs_eval_legendre_two_mul_sub_one_le_one 3 (Ioc_subset_Icc_self hx)
    have hq : (1 / 10 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := by
      gcongr
      linarith
    have hterm := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht.1.le
    unfold shape
    linarith [ht.2]
  · have hs : Real.sqrt (3 / 5) < 4 / 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hroot : (1 + Real.sqrt (3 / 5)) / 2 < 9 / 10 := by linarith
    have hp : 0 < perturbation x := by
      simpa only [perturbation] using
        eval_legendre_three_two_mul_sub_one_signs.2.2.2 x (hroot.trans (lt_of_not_ge h))
    unfold shape
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos ht.1 hp)

private def perturbationPdf : Pdf (Species LightFlavor) := fun _ x _ => perturbation x

private def regionShape (t : ℝ) : Pdf (Species LightFlavor) :=
  weight (fun _ => 3) (modelPdf (Species LightFlavor) 0 2) +
    weight (fun _ => t) perturbationPdf

private def regionDensity (t : ℝ) : Pdf (Species LightFlavor) :=
  weight fourRegionSpeciesWeight
    (fun i x Q2 => (Ioc (0 : ℝ) 1).indicator (regionShape t i · Q2) x)

private lemma regionDensity_apply (t : ℝ) (i : Species LightFlavor) (x Q2 : ℝ) :
    regionDensity t i x Q2 = fourRegionSpeciesWeight i * (Ioc (0 : ℝ) 1).indicator (shape t) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [regionDensity, weight_apply, indicator_of_mem hx, regionShape, Pi.add_apply,
      modelPdf_apply_of_mem_Icc _ _ _ (Ioc_subset_Icc_self hx), pow_zero, one_mul,
      perturbationPdf, shape]
  · simp only [regionDensity, weight_apply, indicator_of_notMem hx]

/-- The free isoscalar reference with normalized quadratic shape, cut off to `(0, 1]`
and strictly positive on `(0, 1)`. -/
def fourRegionReference : Pdf (Species LightFlavor) := regionDensity 0

/-- The four-region density with a shifted cubic Legendre perturbation of the free isoscalar
reference. For carbon-12 and other isoscalar nuclei it satisfies the nuclear sum rules. -/
def fourRegionModel (nuc : Nucleus) : NuclearPdf nuc (Species LightFlavor) :=
  ofFreeNucleon nuc (regionDensity (1 / 1000)) (fun i x Q2 hx => by
    simp only [regionDensity, weight_apply, indicator_of_notMem hx, mul_zero])

private lemma fourRegionModel_perNucleon :
    (fourRegionModel nuc).perNucleon = regionDensity (1 / 1000) := by
  simp only [fourRegionModel, ofFreeNucleon_perNucleon]

/-- The free-reference density as a species-weighted quadratic cut off to `(0, 1]`. -/
lemma fourRegionReference_apply (i : Species LightFlavor) (x Q2 : ℝ) :
    fourRegionReference i x Q2 =
      fourRegionSpeciesWeight i * (Ioc (0 : ℝ) 1).indicator (fun y => 3 * (1 - y) ^ 2) x := by
  have hshape : shape 0 = fun y => 3 * (1 - y) ^ 2 := by
    funext y
    simp only [shape, zero_mul, add_zero]
  rw [fourRegionReference, regionDensity_apply, hshape]

/-- The per-nucleon density is a species-weighted perturbed quadratic cut off to `(0, 1]`. -/
lemma fourRegionModel_perNucleon_apply (i : Species LightFlavor) (x Q2 : ℝ) :
    (fourRegionModel nuc).perNucleon i x Q2 =
      fourRegionSpeciesWeight i * (Ioc (0 : ℝ) 1).indicator
        (fun y => 3 * (1 - y) ^ 2 + (1 / 1000 : ℝ) * (legendre 3).eval (2 * y - 1)) x := by
  rw [fourRegionModel_perNucleon, regionDensity_apply]
  unfold shape perturbation
  rfl

/-- The reference vanishes outside the cutoff interval `(0, 1]`. -/
@[simp] lemma fourRegionReference_eq_zero_of_notMem (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : fourRegionReference i x Q2 = 0 := by
  rw [fourRegionReference_apply, indicator_of_notMem hx, mul_zero]

/-- The reference vanishes at the right endpoint. -/
@[simp] lemma fourRegionReference_apply_one (i : Species LightFlavor) (Q2 : ℝ) :
    fourRegionReference i 1 Q2 = 0 := by
  have hx : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  rw [fourRegionReference_apply, indicator_of_mem hx]
  simp

/-- The per-nucleon density vanishes outside the half-open unit interval. -/
@[simp] lemma fourRegionModel_perNucleon_eq_zero_of_notMem (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : (fourRegionModel nuc).perNucleon i x Q2 = 0 := by
  rw [fourRegionModel_perNucleon_apply, indicator_of_notMem hx, mul_zero]

private lemma regionDensity_momentIntegrand (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ) (k : ℕ) :
    (fun x => x ^ k * regionDensity t i x Q2) =
      (Ioc (0 : ℝ) 1).indicator (fun x => x ^ k * (fourRegionSpeciesWeight i * shape t x)) := by
  funext x
  rw [regionDensity_apply, ← indicator_mul_right _ (fun _ : ℝ => fourRegionSpeciesWeight i),
    ← indicator_mul_right _ (fun y : ℝ => y ^ k)]

private lemma integrable_pow_mul_regionDensity (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ)
    (k : ℕ) : Integrable fun x => x ^ k * regionDensity t i x Q2 := by
  rw [regionDensity_momentIntegrand]
  have hc : Continuous fun x => x ^ k * (fourRegionSpeciesWeight i * shape t x) :=
    (continuous_id.pow k).mul (continuous_const.mul (continuous_shape t))
  exact hc.integrableOn_Ioc.integrable_indicator measurableSet_Ioc

private lemma integrable_regionDensity (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ) :
    Integrable fun x => regionDensity t i x Q2 := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_regionDensity t i Q2 0

private lemma mellinMoment_regionDensity (t : ℝ) (i : Species LightFlavor) (Q2 : ℝ)
    {k : ℕ} (hk : k < 3) :
    mellinMoment (regionDensity t) k i Q2 =
      fourRegionSpeciesWeight i * (3 * (2 * (((k : ℝ) + 1) * (k + 2) * (k + 3))⁻¹)) := by
  have hbase : IntervalIntegrable
      (fun x => x ^ k * weight (fun _ => 3) (modelPdf (Species LightFlavor) 0 2) i x Q2)
      volume 0 1 := by
    exact (((regularity_modelPdf _ 0 2).weight (fun _ => 3)).momentIntegrable
      k i Q2).intervalIntegrable
  have hcorrection : IntervalIntegrable
      (fun x => x ^ k * weight (fun _ => t) perturbationPdf i x Q2) volume 0 1 := by
    have hc : Continuous (fun x => x ^ k * (t * perturbation x)) :=
      (continuous_id.pow k).mul (continuous_const.mul contDiff_perturbation.continuous)
    simp only [weight_apply, perturbationPdf]
    exact hc.intervalIntegrable _ _
  have hcubic : mellinMoment perturbationPdf k i Q2 = 0 := by
    rw [mellinMoment_eq_setIntegral_Ioc]
    simpa only [perturbationPdf, perturbation] using
      setIntegral_Ioc_pow_mul_legendre_two_mul_sub_one_of_lt hk
  have hcut : mellinMoment (fun j x q => (Ioc (0 : ℝ) 1).indicator (regionShape t j · q) x)
      k i Q2 = mellinMoment (regionShape t) k i Q2 := by
    rw [mellinMoment_eq_intervalIntegral, intervalIntegral_pow_mul_indicator_eq_mellinMoment le_rfl]
  rw [regionDensity, mellinMoment_weight, hcut, regionShape, mellinMoment_add hbase hcorrection]
  simp [hcubic]

/-- The reference's Mellin moments below degree three are those of the weighted quadratic. -/
theorem mellinMoment_fourRegionReference (i : Species LightFlavor) (Q2 : ℝ)
    {k : ℕ} (hk : k < 3) :
    mellinMoment fourRegionReference k i Q2 =
      fourRegionSpeciesWeight i * (3 * (2 * (((k : ℝ) + 1) * (k + 2) * (k + 3))⁻¹)) := by
  rw [fourRegionReference, mellinMoment_regionDensity _ _ _ hk]

/-- The perturbation leaves the model's first three per-species Mellin moments unchanged. -/
theorem mellinMoment_fourRegionModel_perNucleon (i : Species LightFlavor) (Q2 : ℝ)
    {k : ℕ} (hk : k < 3) :
    mellinMoment (fourRegionModel nuc).perNucleon k i Q2 =
      mellinMoment fourRegionReference k i Q2 := by
  rw [fourRegionModel_perNucleon, mellinMoment_regionDensity _ _ _ hk,
    mellinMoment_fourRegionReference _ _ hk]

private lemma integral_pow_mul_regionDensity {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (i : Species LightFlavor) (Q2 : ℝ) {k : ℕ} (hk : k < 3) :
    (∫ x in (0 : ℝ)..a, x ^ k * regionDensity t i x Q2) =
      fourRegionSpeciesWeight i * (3 * (2 * (((k : ℝ) + 1) * (k + 2) * (k + 3))⁻¹)) := by
  have hcut (b : ℝ) (hb : 1 ≤ b) :
      (∫ x in (0 : ℝ)..b, x ^ k * regionDensity t i x Q2) =
        mellinMoment (weight fourRegionSpeciesWeight (regionShape t)) k i Q2 := by
    simpa only [regionDensity, weight_apply,
      ← indicator_mul_right _ (fun _ : ℝ => fourRegionSpeciesWeight i)] using
      intervalIntegral_pow_mul_indicator_eq_mellinMoment hb
        (weight fourRegionSpeciesWeight (regionShape t)) k i Q2
  rw [← mellinMoment_regionDensity t i Q2 hk, mellinMoment_eq_intervalIntegral,
    hcut a ha, hcut 1 le_rfl]

private lemma integral_regionDensity_eq_speciesWeight {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (i : Species LightFlavor) (Q2 : ℝ) :
    (∫ x in (0 : ℝ)..a, regionDensity t i x Q2) = fourRegionSpeciesWeight i := by
  have hm := integral_pow_mul_regionDensity ha t i Q2 (k := 0) (by decide)
  norm_num at hm
  exact hm

private lemma valenceNumber_regionDensity (t : ℝ) (i : LightFlavor) (Q2 : ℝ) :
    PDF.valenceNumber (regionDensity t) i Q2 =
      fourRegionSpeciesWeight (.quark i) - fourRegionSpeciesWeight (.antiquark i) := by
  rw [PDF.valenceNumber_def]
  simp_rw [mellinMoment_eq_intervalIntegral, pow_zero, one_mul,
    integral_regionDensity_eq_speciesWeight le_rfl]

private lemma fourRegionModel_numberSumRule (i : LightFlavor) (Q2 : ℝ) :
    (fourRegionModel nuc).NumberSumRule i Q2
      (fourRegionSpeciesWeight (.quark i) - fourRegionSpeciesWeight (.antiquark i)) := by
  have hint (s : Species LightFlavor) :
      IntervalIntegrable (fun x => (fourRegionModel nuc).perNucleon s x Q2) volume 0
        nuc.massNumber := by
    rw [fourRegionModel_perNucleon]
    exact (integrable_regionDensity _ _ _).intervalIntegrable
  have hm (s : Species LightFlavor) :
      (∫ x in (0 : ℝ)..nuc.massNumber, (fourRegionModel nuc).perNucleon s x Q2) =
        fourRegionSpeciesWeight s := by
    simp only [fourRegionModel_perNucleon,
      integral_regionDensity_eq_speciesWeight nuc.one_le_cast_massNumber]
  exact NumberSumRule.of_integral_eq (hint _) (hint _) (hm (.quark i)) (hm (.antiquark i))

private lemma sum_integral_mul_regionDensity {a : ℝ} (ha : 1 ≤ a) (t Q2 : ℝ) :
    ∑ i, (∫ x in (0 : ℝ)..a, x * regionDensity t i x Q2) = 1 := by
  have hm (i : Species LightFlavor) :
      (∫ x in (0 : ℝ)..a, x * regionDensity t i x Q2) = fourRegionSpeciesWeight i * (1 / 4) := by
    have h := integral_pow_mul_regionDensity ha t i Q2 (k := 1) (by decide)
    norm_num at h
    exact h
  simp_rw [hm]
  rw [Species.sum_univ, LightFlavor.sum_univ, LightFlavor.sum_univ]
  norm_num [fourRegionSpeciesWeight]

/-- The model carries unit total momentum per nucleon for any nucleus. -/
theorem fourRegionModel_momentumSumRule (Q2 : ℝ) :
    (fourRegionModel nuc).MomentumSumRule Q2 := by
  simpa only [momentumSumRule_iff, fourRegionModel_perNucleon] using
    sum_integral_mul_regionDensity nuc.one_le_cast_massNumber (1 / 1000) Q2

/-- The model has zero net strange valence for any nucleus. -/
theorem fourRegionModel_noOtherNetValence (Q2 : ℝ) :
    (fourRegionModel nuc).NoOtherNetValence .u .d Q2 := by
  apply (noOtherNetValence_iff ..).2
  intro j hu hd
  cases j with
  | u => exact (hu rfl).elim
  | d => exact (hd rfl).elim
  | s => simpa [fourRegionSpeciesWeight] using (fourRegionModel_numberSumRule (nuc := nuc) .s Q2)

/-- The model satisfies the up and down number sum rules, has zero net strange valence,
and carries unit total momentum per nucleon for each isoscalar nucleus. -/
theorem fourRegionModel_sumRules (hIso : nuc.IsIsoscalar) (Q2 : ℝ) :
    (fourRegionModel nuc).NumberSumRule .u Q2 nuc.upValenceCount ∧
      (fourRegionModel nuc).NumberSumRule .d Q2 nuc.downValenceCount ∧
      (fourRegionModel nuc).NoOtherNetValence .u .d Q2 ∧
      (fourRegionModel nuc).MomentumSumRule Q2 := by
  refine ⟨?_, ?_, fourRegionModel_noOtherNetValence Q2, fourRegionModel_momentumSumRule Q2⟩
  · rw [Nucleus.upValenceCount_of_isIsoscalar _ hIso]
    convert fourRegionModel_numberSumRule (nuc := nuc) .u Q2 using 1
    norm_num [fourRegionSpeciesWeight]
  · rw [Nucleus.downValenceCount_of_isIsoscalar _ hIso]
    convert fourRegionModel_numberSumRule (nuc := nuc) .d Q2 using 1
    norm_num [fourRegionSpeciesWeight]

/-- The free isoscalar reference carries unit total momentum, with up and down valence
numbers `3/2` and zero strange valence. -/
theorem fourRegionReference_sumRules (Q2 : ℝ) :
    (∑ i, mellinMoment fourRegionReference 1 i Q2) = 1 ∧
      PDF.valenceNumber fourRegionReference .u Q2 = 3 / 2 ∧
      PDF.valenceNumber fourRegionReference .d Q2 = 3 / 2 ∧
      PDF.valenceNumber fourRegionReference .s Q2 = 0 := by
  constructor
  · simpa only [mellinMoment_eq_intervalIntegral, pow_one, fourRegionReference] using
      sum_integral_mul_regionDensity le_rfl 0 Q2
  · norm_num [fourRegionReference, valenceNumber_regionDensity, fourRegionSpeciesWeight]

/-- The isoscalar reference has equal up and down quark densities and equal up and down
antiquark densities. -/
theorem fourRegionReference_quark_u_eq_d_and_antiquark_u_eq_d (x Q2 : ℝ) :
    fourRegionReference (.quark .u) x Q2 = fourRegionReference (.quark .d) x Q2 ∧
      fourRegionReference (.antiquark .u) x Q2 = fourRegionReference (.antiquark .d) x Q2 := by
  simp only [fourRegionReference_apply, fourRegionSpeciesWeight_quark_u,
    fourRegionSpeciesWeight_quark_d, fourRegionSpeciesWeight_antiquark, and_self]

/-- The per-nucleon density is strictly positive on the cutoff interval `(0, 1]`. -/
theorem fourRegionModel_perNucleon_pos (i : Species LightFlavor) (Q2 : ℝ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < (fourRegionModel nuc).perNucleon i x Q2 := by
  rw [fourRegionModel_perNucleon, regionDensity_apply, indicator_of_mem hx]
  exact mul_pos (fourRegionSpeciesWeight_pos i) (shape_pos (by norm_num) hx)

/-- The model is pointwise nonnegative. -/
theorem fourRegionModel_perNucleon_nonneg (i : Species LightFlavor) (x Q2 : ℝ) :
    0 ≤ (fourRegionModel nuc).perNucleon i x Q2 := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · exact (fourRegionModel_perNucleon_pos i Q2 hx).le
  · rw [fourRegionModel_perNucleon_eq_zero_of_notMem i Q2 hx]

/-- The reference is pointwise nonnegative. -/
theorem fourRegionReference_nonneg (i : Species LightFlavor) (x Q2 : ℝ) :
    0 ≤ fourRegionReference i x Q2 := by
  rw [fourRegionReference_apply]
  exact mul_nonneg (fourRegionSpeciesWeight_pos i).le
    (indicator_apply_nonneg fun _ => by positivity)

private lemma referenceShape_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 3 * (1 - x) ^ 2 :=
  mul_pos (by norm_num) (pow_pos (sub_pos.2 hx.2) _)

/-- The reference is strictly positive on `(0, 1)`. -/
theorem fourRegionReference_pos (i : Species LightFlavor) (Q2 : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < fourRegionReference i x Q2 := by
  rw [fourRegionReference_apply, indicator_of_mem (Ioo_subset_Ioc_self hx)]
  exact mul_pos (fourRegionSpeciesWeight_pos i) (referenceShape_pos hx)

/-- Every reference moment integrand is integrable. -/
theorem integrable_pow_mul_fourRegionReference (i : Species LightFlavor) (Q2 : ℝ) (k : ℕ) :
    Integrable fun x => x ^ k * fourRegionReference i x Q2 := by
  rw [fourRegionReference]
  exact integrable_pow_mul_regionDensity 0 i Q2 k

/-- Every per-nucleon moment integrand of the model is integrable. -/
theorem integrable_pow_mul_fourRegionModel_perNucleon (i : Species LightFlavor) (Q2 : ℝ) (k : ℕ) :
    Integrable fun x => x ^ k * (fourRegionModel nuc).perNucleon i x Q2 := by
  simpa only [fourRegionModel_perNucleon] using
    integrable_pow_mul_regionDensity (1 / 1000) i Q2 k

/-- The reference satisfies the PDF support, nonnegativity, and regularity assumptions. -/
theorem fourRegionReference_assumptions : PDF.Assumptions fourRegionReference where
  support i _ Q2 hx := fourRegionReference_eq_zero_of_notMem i Q2
    (fun h => hx.elim (fun hlt => h.1.not_gt hlt) (fun hlt => h.2.not_gt hlt))
  nonneg i x Q2 _ _ := fourRegionReference_nonneg i x Q2
  measurable i Q2 := by
    rw [fourRegionReference]
    exact (integrable_regionDensity 0 i Q2).aestronglyMeasurable
  momentIntegrable k i Q2 := integrable_pow_mul_fourRegionReference i Q2 k

/-- The per-nucleon density satisfies the analytic PDF assumptions. -/
theorem fourRegionModel_regularity : PDF.Regularity (fourRegionModel nuc).perNucleon where
  measurable i Q2 := by
    rw [fourRegionModel_perNucleon]
    exact (integrable_regionDensity (1 / 1000) i Q2).aestronglyMeasurable
  momentIntegrable k i Q2 := integrable_pow_mul_fourRegionModel_perNucleon i Q2 k

private lemma modificationRatio_fourRegionModel_eq (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (fourRegionModel nuc).modificationRatio fourRegionReference i x Q2 =
      1 + (1 / 1000 : ℝ) * perturbation x / (3 * (1 - x) ^ 2) := by
  simp only [modificationRatio_def, fourRegionModel_perNucleon, regionDensity_apply, shape,
    fourRegionReference_apply, indicator_of_mem (Ioo_subset_Ioc_self hx)]
  field_simp [(fourRegionSpeciesWeight_pos i).ne', sub_ne_zero.mpr hx.2.ne']

/-- In the interior of the unit interval the nuclear modification ratio is one plus the
shifted Legendre perturbation divided by the quadratic reference shape. -/
theorem modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (fourRegionModel nuc).modificationRatio fourRegionReference i x Q2 =
      1 + (1 / 1000 : ℝ) * (legendre 3).eval (2 * x - 1) / (3 * (1 - x) ^ 2) := by
  simpa only [perturbation] using modificationRatio_fourRegionModel_eq i Q2 hx

private lemma modificationRatio_fourRegionModel_lt_one (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : perturbation x < 0) :
    (fourRegionModel nuc).modificationRatio fourRegionReference i x Q2 < 1 := by
  rw [modificationRatio_fourRegionModel_eq i Q2 hx, add_lt_iff_neg_left,
    div_lt_iff₀ (referenceShape_pos hx), zero_mul]
  exact mul_neg_of_pos_of_neg (by norm_num) hp

private lemma one_lt_modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : 0 < perturbation x) :
    1 < (fourRegionModel nuc).modificationRatio fourRegionReference i x Q2 := by
  rw [modificationRatio_fourRegionModel_eq i Q2 hx, lt_add_iff_pos_right,
    div_pos_iff_of_pos_right (referenceShape_pos hx)]
  exact mul_pos (by norm_num) hp

/-- The nuclear modification ratio is smooth in the interior of the unit interval. -/
theorem contDiffOn_modificationRatio_fourRegionModel (i : Species LightFlavor) (Q2 : ℝ) :
    ContDiffOn ℝ ∞ ((fourRegionModel nuc).modificationRatio fourRegionReference i · Q2)
      (Ioo (0 : ℝ) 1) := by
  refine ContDiffOn.congr ?_ (fun x hx => modificationRatio_fourRegionModel_eq i Q2 hx)
  have hp : ContDiff ℝ ∞ (fun x => (1 / 1000 : ℝ) * perturbation x) :=
    contDiff_const.mul contDiff_perturbation
  have hb : ContDiff ℝ ∞ (fun x : ℝ => 3 * (1 - x) ^ 2) := by fun_prop
  exact contDiffOn_const.add (hp.contDiffOn.div hb.contDiffOn fun _ hx =>
    (referenceShape_pos hx).ne')

/-- The nuclear modification ratio tends to positive infinity as `x` approaches `1`
from below. -/
theorem tendsto_modificationRatio_fourRegionModel_nhdsLT_one_atTop (i : Species LightFlavor)
    (Q2 : ℝ) :
    Tendsto ((fourRegionModel nuc).modificationRatio fourRegionReference i · Q2)
      (𝓝[<] 1) atTop := by
  have hp : Continuous (fun x => (1 / 1000 : ℝ) * perturbation x) :=
    continuous_const.mul contDiff_perturbation.continuous
  have hp₁ : perturbation 1 = 1 := by norm_num [perturbation]
  have hnum : Tendsto (fun x => (1 / 1000 : ℝ) * perturbation x) (𝓝[<] 1) (𝓝 (1 / 1000)) := by
    simpa only [hp₁, mul_one] using hp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
  have hlim := hnum.div_mul_sub_pow_nhdsLT_atTop (c := 3) (n := 2)
    (by norm_num) (by norm_num) (by decide)
  refine (tendsto_atTop_add_const_left _ 1 hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  exact (modificationRatio_fourRegionModel_eq i Q2 hx).symm

/-- The ratio exhibits shadowing, antishadowing, EMC depletion, and a Fermi rise for the gluon
and the up, down, and strange quarks and antiquarks at every scale. The boundaries are
`(1 - √(3/5))/2`, `1/2`, and `(1 + √(3/5))/2`. -/
theorem fourRegionModel_regions (i : Species LightFlavor) (Q2 : ℝ) :
    let a := (1 - Real.sqrt (3 / 5)) / 2
    let c := (1 + Real.sqrt (3 / 5)) / 2
    let R := (fun x => (fourRegionModel nuc).modificationRatio fourRegionReference i x Q2)
    (0 < a ∧ a < 1 / 2 ∧ 1 / 2 < c ∧ c < 1) ∧
      Shadowing R a ∧ Antishadowing R a (1 / 2) ∧ EMCDepletion R (1 / 2) c ∧ FermiRise R c := by
  intro a c R
  have hs : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hs' : Real.sqrt (3 / 5) < 1 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < 1 / 2 := by dsimp [a]; linarith
  have hbc : (1 / 2 : ℝ) < c := by dsimp [c]; linarith
  have hc : c < 1 := by dsimp [c]; linarith
  obtain ⟨hshadow, hanti, hemc, hfermi⟩ := eval_legendre_three_two_mul_sub_one_signs
  rw [shadowing_iff, antishadowing_iff, emcDepletion_iff, fermiRise_iff]
  refine ⟨⟨ha, hab, hbc, hc⟩, fun x hx => ?_, fun x hx => ?_, ⟨hc, fun x hx => ?_⟩,
    ⟨hc, fun x hx => ?_, tendsto_modificationRatio_fourRegionModel_nhdsLT_one_atTop i Q2⟩⟩
  · exact modificationRatio_fourRegionModel_lt_one i Q2
      ⟨hx.1, hx.2.trans (hab.trans (hbc.trans hc))⟩ (hshadow x hx.2)
  · exact one_lt_modificationRatio_fourRegionModel i Q2
      ⟨ha.trans hx.1, hx.2.trans (hbc.trans hc)⟩ (hanti x hx)
  · exact modificationRatio_fourRegionModel_lt_one i Q2
      ⟨ha.trans (hab.trans hx.1), hx.2.trans hc⟩ (hemc x hx)
  · exact one_lt_modificationRatio_fourRegionModel i Q2
      ⟨ha.trans (hab.trans (hbc.trans hx.1)), hx.2⟩ (hfermi x hx.1)

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
