/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Regions
import EpsilonEridani.Particles.Parton.PDF.Model

/-!
# EMC depletion at fixed nuclear sum rules

The number and momentum sum rules permit different depletion depths for the same nucleus.
The witnesses interpolate between the existing model shapes `(2/3) (1 - x)^2 (1 + 5x)`
and `1 - x`. The two shapes have the same number and momentum moments. Each is weighted by
twice the corresponding per-nucleon valence count, with other species set to zero.
The reference is the proton-neutron mixture with the same isospin content as the nucleus,
using the first shape for both nucleons. On `(3/10, 3/5)` both up and down ratios decrease
with the interpolation parameter. For `0 ≤ t ≤ 1` both ratios attain their minimum `1 - t/6`
at `x = 2/5`.

See D. F. Geesaman, K. Saito and A. W. Thomas, *The nuclear EMC effect*,
Ann. Rev. Nucl. Part. Sci. **45** (1995) 337, for the observed depletion.
The two model shapes and their moments come from `PDF.momentMatchedExponentTwoModelPdf`
and `PDF.modelPdf`.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei Set MeasureTheory

private def emcWeight (nuc : Nucleus) : Species LightFlavor → ℝ
  | .quark .u => 2 * nuc.upValenceCount
  | .quark .d => 2 * nuc.downValenceCount
  | _ => 0

private def emcShape (t : ℝ) : Pdf (Species LightFlavor) :=
  AffineMap.lineMap (momentMatchedExponentTwoModelPdf _) (modelPdf _ 0 1) t

private lemma emcShape_eq_add_weight (t : ℝ) :
    emcShape t = weight (fun _ => 1 - t) (momentMatchedExponentTwoModelPdf _) +
      weight (fun _ => t) (modelPdf _ 0 1) :=
  AffineMap.lineMap_apply_module _ _ _

private lemma emcWeight_pos (nuc : Nucleus) (i : LightFlavor) (hi : i = .u ∨ i = .d) :
    0 < emcWeight nuc (.quark i) := by
  have hA := nuc.cast_massNumber_pos (α := ℝ)
  have hn := nuc.cast_neutronNumber (α := ℝ)
  have hz : (0 : ℝ) ≤ nuc.protonNumber := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ nuc.neutronNumber := Nat.cast_nonneg _
  rcases hi with rfl | rfl
  · rw [emcWeight, Nucleus.upValenceCount_def]
    exact mul_pos (by norm_num) (div_pos (by linarith) hA)
  · rw [emcWeight, Nucleus.downValenceCount_def]
    exact mul_pos (by norm_num) (div_pos (by linarith) hA)

private lemma emcWeight_nonneg (nuc : Nucleus) (s : Species LightFlavor) :
    0 ≤ emcWeight nuc s := by
  cases s with
  | quark i =>
    cases i with
    | u => exact (emcWeight_pos nuc _ (Or.inl rfl)).le
    | d => exact (emcWeight_pos nuc _ (Or.inr rfl)).le
    | s => simp [emcWeight]
  | antiquark => simp [emcWeight]
  | gluon => simp [emcWeight]

/-- The up and down valence densities of a nucleus with a linear interpolation between two
moment-matched shapes. For `0 ≤ t ≤ 1` this interpolates between the quadratic-endpoint reference
shape and the linear-endpoint shape. Only the two light valence quarks carry density. -/
def emcDepletionModel (nuc : Nucleus) (t : ℝ) : NuclearPdf nuc (Species LightFlavor) :=
  ofFreeNucleon nuc (fun s x Q2 =>
    (Ioc (0 : ℝ) 1).indicator (fun y => weight (emcWeight nuc) (emcShape t) s y Q2) x)
    (fun _ _ _ hx => indicator_of_notMem hx _)

private lemma emcModel_apply (nuc : Nucleus) (t : ℝ) (s : Species LightFlavor) (x Q2 : ℝ) :
    (emcDepletionModel nuc t).perNucleon s x Q2 =
      (Ioc (0 : ℝ) 1).indicator (fun y => emcWeight nuc s * emcShape t s y Q2) x := by
  simp only [emcDepletionModel, ofFreeNucleon_perNucleon, weight_apply]

/-- On `(0, 1]` the model is the weighted interpolation of the two polynomial shapes.
Outside this interval every species vanishes. -/
@[simp]
theorem emcDepletionModel_perNucleon_apply (nuc : Nucleus) (t : ℝ) (s : Species LightFlavor)
    (x Q2 : ℝ) :
    (emcDepletionModel nuc t).perNucleon s x Q2 =
      (Ioc (0 : ℝ) 1).indicator (fun y =>
        (match s with
          | .quark .u => 2 * nuc.upValenceCount
          | .quark .d => 2 * nuc.downValenceCount
          | _ => 0) *
        ((1 - t) * (2 / 3 * (1 - y) ^ 2 * (1 + 5 * y)) + t * (1 - y))) x := by
  rw [emcModel_apply]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hx]
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    simp only [emcShape_eq_add_weight, Pi.add_apply, weight_apply,
      momentMatchedExponentTwoModelPdf_apply_of_mem_Icc _ hx',
      modelPdf_apply_of_mem_Icc _ _ _ hx', pow_zero, pow_one, one_mul, emcWeight]
    cases s with
    | quark i => cases i <;> rfl
    | antiquark => rfl
    | gluon => rfl
  · simp [hx]

/-- All species of the interpolated model have nonnegative density for `0 ≤ t ≤ 1`. -/
theorem emcDepletionModel_perNucleon_nonneg (nuc : Nucleus) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : Species LightFlavor) (x Q2 : ℝ) :
    0 ≤ (emcDepletionModel nuc t).perNucleon s x Q2 := by
  rw [emcModel_apply]
  refine indicator_apply_nonneg fun hx => mul_nonneg (emcWeight_nonneg nuc s) ?_
  have h := (assumptions_momentMatchedExponentTwoModelPdf (Species LightFlavor)).weight
    (w := fun _ => 1 - t) (fun _ => sub_nonneg.mpr ht.2)
  rw [emcShape_eq_add_weight]
  exact (h.add ((assumptions_modelPdf _ 0 1).weight fun _ => ht.1)).nonneg s x Q2 hx.1.le hx.2

private lemma emcShape_regular (t : ℝ) : Regularity (emcShape t) := by
  rw [emcShape_eq_add_weight]
  exact ((assumptions_momentMatchedExponentTwoModelPdf _).regularity.weight _).add
    ((regularity_modelPdf _ 0 1).weight _)

private lemma emcShape_mellinMoment (t : ℝ) {k : ℕ} (hk : k ≤ 1)
    (s : Species LightFlavor) (Q2 : ℝ) :
    mellinMoment (emcShape t) k s Q2 = ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 2)⁻¹ := by
  have hquad := (assumptions_momentMatchedExponentTwoModelPdf (Species LightFlavor)).regularity
  have hlin := regularity_modelPdf (Species LightFlavor) 0 1
  rw [emcShape_eq_add_weight, mellinMoment_add
    ((hquad.weight _).momentIntervalIntegrable k s Q2 0 1)
    ((hlin.weight _).momentIntervalIntegrable k s Q2 0 1)]
  simp only [mellinMoment_weight, mellinMoment_modelPdf_zero_one]
  interval_cases k
  · rw [mellinMoment_zero_momentMatchedExponentTwoModelPdf]
    norm_num
    ring
  · rw [mellinMoment_one_momentMatchedExponentTwoModelPdf]
    norm_num
    ring

private lemma emcModel_momentIntegrand (nuc : Nucleus) (t : ℝ) (k : ℕ)
    (s : Species LightFlavor) (Q2 : ℝ) :
    (fun x => x ^ k * (emcDepletionModel nuc t).perNucleon s x Q2) =
      (Ioc (0 : ℝ) 1).indicator (fun x => x ^ k * weight (emcWeight nuc) (emcShape t) s x Q2) := by
  funext x
  rw [emcModel_apply, ← indicator_mul_right _ (fun y : ℝ => y ^ k)]
  simp only [weight_apply]

/-- Each Mellin-moment integrand of the model is integrable. -/
theorem integrable_pow_mul_emcDepletionModel_perNucleon (nuc : Nucleus) (t : ℝ)
    (k : ℕ) (s : Species LightFlavor) (Q2 : ℝ) :
    Integrable (fun x => x ^ k * (emcDepletionModel nuc t).perNucleon s x Q2) := by
  rw [emcModel_momentIntegrand]
  exact (((emcShape_regular t).weight (emcWeight nuc)).momentIntegrable k s Q2).indicator
    measurableSet_Ioc

private lemma emcModel_integral_moment (nuc : Nucleus) (t : ℝ) (k : ℕ)
    (s : Species LightFlavor) (Q2 : ℝ) :
    (∫ x in (0 : ℝ)..nuc.massNumber, x ^ k * (emcDepletionModel nuc t).perNucleon s x Q2) =
      mellinMoment (weight (emcWeight nuc) (emcShape t)) k s Q2 := by
  have hcut : (emcDepletionModel nuc t).perNucleon = fun j x q =>
      (Ioc (0 : ℝ) 1).indicator (weight (emcWeight nuc) (emcShape t) j · q) x := by
    funext j x q
    exact emcModel_apply nuc t j x q
  rw [intervalIntegral_pow_mul_eq_mellinMoment_of_eq_zero nuc.one_le_cast_massNumber, hcut,
    mellinMoment_Ioc_indicator]
  intro x hx
  have hx' : x ∉ Ioc (0 : ℝ) 1 := fun h => hx.1.not_ge h.2
  rw [emcModel_apply, indicator_of_notMem hx']

private def emcModel_sumRuleAssumptions (nuc : Nucleus) (t : ℝ) :
    SumRuleAssumptions (weight (emcWeight nuc) (emcShape t)) := by
  refine sumRuleAssumptionsWeight (m₀ := fun _ => 1 / 2) (fun s Q2 => ?_) (fun Q2 => ?_)
  · rw [emcShape_mellinMoment t (by decide : 0 ≤ 1)]
    norm_num
  · simp only [emcShape_mellinMoment t (le_refl 1), Nat.cast_one, Species.sum_univ,
      LightFlavor.sum_univ, emcWeight, zero_mul, add_zero]
    norm_num
    linarith [nuc.upValenceCount_add_downValenceCount]

private lemma emcModel_numberSumRule (nuc : Nucleus) (t : ℝ) (i : LightFlavor) (Q2 : ℝ) :
    (emcDepletionModel nuc t).NumberSumRule i Q2 (emcWeight nuc (.quark i) / 2) := by
  have hint (s : Species LightFlavor) :
      IntervalIntegrable (fun x => (emcDepletionModel nuc t).perNucleon s x Q2)
        volume 0 nuc.massNumber := by
    simpa only [pow_zero, one_mul] using
      (integrable_pow_mul_emcDepletionModel_perNucleon nuc t 0 s Q2).intervalIntegrable
  have hmoment (s : Species LightFlavor) :
      (∫ x in (0 : ℝ)..nuc.massNumber, (emcDepletionModel nuc t).perNucleon s x Q2) =
        mellinMoment (weight (emcWeight nuc) (emcShape t)) 0 s Q2 := by
    simpa only [pow_zero, one_mul] using emcModel_integral_moment nuc t 0 s Q2
  have hrule := NumberSumRule.of_quark_integral_eq_of_antiquark_integral_eq
    (hint (.quark i)) (hint (.antiquark i)) (hmoment (.quark i)) (hmoment (.antiquark i))
  rw [← PDF.valenceNumber_def,
    valenceNumber_eq_sub_valenceTarget (emcModel_sumRuleAssumptions nuc t)] at hrule
  have htarget (s : Species LightFlavor) :
      (emcModel_sumRuleAssumptions nuc t).valenceTarget s = emcWeight nuc s * (1 / 2) := by
    rw [emcModel_sumRuleAssumptions, sumRuleAssumptionsWeight_valenceTarget]
  simpa [htarget, emcWeight, div_eq_mul_inv] using hrule

/-- The interpolation preserves both valence counts and zero net valence for every other
flavour. The baryon-number rule then follows from `baryonNumber_eq_one`. -/
theorem numberSumRules_emcDepletionModel (nuc : Nucleus) (t Q2 : ℝ) :
    (emcDepletionModel nuc t).NumberSumRule .u Q2 nuc.upValenceCount ∧
      (emcDepletionModel nuc t).NumberSumRule .d Q2 nuc.downValenceCount ∧
      (emcDepletionModel nuc t).NoOtherNetValence .u .d Q2 := by
  refine ⟨?_, ?_, (noOtherNetValence_iff ..).2 ?_⟩
  · convert emcModel_numberSumRule nuc t .u Q2 using 1
    simp [emcWeight]
  · convert emcModel_numberSumRule nuc t .d Q2 using 1
    simp [emcWeight]
  · intro i hu hd
    cases i
    · exact (hu rfl).elim
    · exact (hd rfl).elim
    · simpa [emcWeight] using emcModel_numberSumRule nuc t .s Q2

/-- The model carries unit total momentum at any interpolation parameter. -/
theorem momentumSumRule_emcDepletionModel (nuc : Nucleus) (t Q2 : ℝ) :
    (emcDepletionModel nuc t).MomentumSumRule Q2 := by
  rw [momentumSumRule_iff]
  calc
    _ = ∑ s, mellinMoment (weight (emcWeight nuc) (emcShape t)) 1 s Q2 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simpa only [pow_one] using emcModel_integral_moment nuc t 1 s Q2
    _ = 1 := (emcModel_sumRuleAssumptions nuc t).momentum Q2

/-- At `t = 0` the reference is the mixture of free proton and neutron models with the same
proton and neutron fractions as the nucleus. -/
theorem perNucleon_emcDepletionModel_zero (nuc : Nucleus) :
    (emcDepletionModel nuc 0).perNucleon =
      nucleonAverage nuc (emcDepletionModel Nucleus.proton 0).perNucleon
        (emcDepletionModel Nucleus.neutron 0).perNucleon := by
  funext s x Q2
  rw [nucleonAverage_apply]
  simp only [emcModel_apply]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hx]
    cases s with
    | quark i =>
      cases i with
      | u =>
        simp only [emcWeight, Nucleus.upValenceCount_proton, Nucleus.upValenceCount_neutron]
        rw [Nucleus.upValenceCount_def]
        ring
      | d =>
        simp only [emcWeight, Nucleus.downValenceCount_proton, Nucleus.downValenceCount_neutron]
        rw [Nucleus.downValenceCount_def]
        ring
      | s => simp [emcWeight]
    | antiquark => simp [emcWeight]
    | gluon => simp [emcWeight]
  · simp [hx]

/-- The up and down modification ratios relative to the reference at `t = 0`, at momentum
fractions where both reference quark densities are positive. -/
theorem modificationRatio_emcDepletionModel_apply (nuc : Nucleus) (t Q2 : ℝ)
    {i : LightFlavor} (hi : i = .u ∨ i = .d) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (emcDepletionModel nuc t).modificationRatio (emcDepletionModel nuc 0).perNucleon
      (.quark i) x Q2 = 1 - t + t * (3 / (2 * (1 - x) * (1 + 5 * x))) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
  rw [modificationRatio_def, emcModel_apply, emcModel_apply]
  simp only [indicator_of_mem (Ioo_subset_Ioc_self hx), emcShape_eq_add_weight, Pi.add_apply,
    weight_apply,
    momentMatchedExponentTwoModelPdf_apply_of_mem_Icc _ hx', modelPdf_apply_of_mem_Icc _ _ _ hx',
    pow_zero, pow_one, one_mul, sub_zero, zero_mul, add_zero,
    mul_div_mul_left _ _ (emcWeight_pos nuc i hi).ne']
  have hx0 := hx.1
  field_simp (disch := positivity)

/-- Any positive interpolation parameter gives EMC depletion on `(3/10, 3/5)` in both valence
quark flavours. -/
theorem emcDepletion_emcDepletionModel (nuc : Nucleus) {t : ℝ} (ht : 0 < t) (Q2 : ℝ)
    {i : LightFlavor} (hi : i = .u ∨ i = .d) :
    EMCDepletion (fun x => (emcDepletionModel nuc t).modificationRatio
      (emcDepletionModel nuc 0).perNucleon (.quark i) x Q2) (3 / 10) (3 / 5) := by
  refine (emcDepletion_iff _ _ _).2 ⟨by norm_num, fun x hx => ?_⟩
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hden : 3 < 2 * (1 - x) * (1 + 5 * x) := by
    nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2), hx.2]
  rw [modificationRatio_emcDepletionModel_apply nuc t Q2 hi hx']
  have hlt : 3 / (2 * (1 - x) * (1 + 5 * x)) < 1 := by
    rwa [div_lt_iff₀ (by linarith), one_mul]
  linarith [mul_lt_mul_of_pos_left hlt ht]

/-- For `0 ≤ t`, the minimum value of either valence modification ratio on `(0, 1)`
is `1 - t/6`. -/
theorem isLeast_modificationRatio_emcDepletionModel (nuc : Nucleus) {t : ℝ} (ht : 0 ≤ t)
    (Q2 : ℝ) {i : LightFlavor} (hi : i = .u ∨ i = .d) :
    IsLeast ((fun x => (emcDepletionModel nuc t).modificationRatio
      (emcDepletionModel nuc 0).perNucleon (.quark i) x Q2) '' Ioo (0 : ℝ) 1) (1 - t / 6) := by
  constructor
  · have hx : (2 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
    refine ⟨2 / 5, hx, ?_⟩
    simp only [modificationRatio_emcDepletionModel_apply nuc t Q2 hi hx]
    norm_num
    ring
  · rintro _ ⟨x, hx, rfl⟩
    simp only [modificationRatio_emcDepletionModel_apply nuc t Q2 hi hx]
    have hden : 0 < 2 * (1 - x) * (1 + 5 * x) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (by linarith [hx.1])
    have hmax : 2 * (1 - x) * (1 + 5 * x) ≤ 18 / 5 := by
      nlinarith [sq_nonneg (x - 2 / 5)]
    have hquot : 5 / 6 ≤ 3 / (2 * (1 - x) * (1 + 5 * x)) := by
      rw [le_div_iff₀ hden]
      linarith
    linarith [mul_le_mul_of_nonneg_left hquot ht]

/-- For each nucleus two nonnegative densities satisfy the same number and momentum sum rules
at every scale and exhibit EMC depletion relative to the same reference. Their minimum valence
ratios are respectively `11/12` and `5/6` for both up and down quarks. -/
theorem exists_models_with_distinct_emcDepletion_depths (nuc : Nucleus) :
    ∃ f g : NuclearPdf nuc (Species LightFlavor),
      ∀ p ∈ ({(f, 11 / 12), (g, 5 / 6)} : Set (NuclearPdf nuc (Species LightFlavor) × ℝ)),
        ∀ Q2, (∀ s x, 0 ≤ p.1.perNucleon s x Q2) ∧
          p.1.NumberSumRule .u Q2 nuc.upValenceCount ∧
          p.1.NumberSumRule .d Q2 nuc.downValenceCount ∧
          p.1.NoOtherNetValence .u .d Q2 ∧ p.1.MomentumSumRule Q2 ∧
          ∀ i : LightFlavor, i = .u ∨ i = .d →
            let R := fun x => p.1.modificationRatio (emcDepletionModel nuc 0).perNucleon
              (.quark i) x Q2
            EMCDepletion R (3 / 10) (3 / 5) ∧ IsLeast (R '' Ioo (0 : ℝ) 1) p.2 := by
  refine ⟨emcDepletionModel nuc (1 / 2), emcDepletionModel nuc 1, ?_⟩
  intro p hp Q2
  have hmodel (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      (∀ s x, 0 ≤ (emcDepletionModel nuc t).perNucleon s x Q2) ∧
        (emcDepletionModel nuc t).NumberSumRule .u Q2 nuc.upValenceCount ∧
        (emcDepletionModel nuc t).NumberSumRule .d Q2 nuc.downValenceCount ∧
        (emcDepletionModel nuc t).NoOtherNetValence .u .d Q2 ∧
        (emcDepletionModel nuc t).MomentumSumRule Q2 ∧
        ∀ i : LightFlavor, i = .u ∨ i = .d →
          let R := fun x => (emcDepletionModel nuc t).modificationRatio
            (emcDepletionModel nuc 0).perNucleon (.quark i) x Q2
          EMCDepletion R (3 / 10) (3 / 5) ∧ IsLeast (R '' Ioo (0 : ℝ) 1) (1 - t / 6) := by
    obtain ⟨hu, hd, hother⟩ := numberSumRules_emcDepletionModel nuc t Q2
    exact ⟨fun s x => emcDepletionModel_perNucleon_nonneg nuc ⟨ht.le, ht'⟩ s x Q2,
      hu, hd, hother, momentumSumRule_emcDepletionModel nuc t Q2,
      fun i hi => ⟨emcDepletion_emcDepletionModel nuc ht Q2 hi,
        isLeast_modificationRatio_emcDepletionModel nuc ht.le Q2 hi⟩⟩
  rcases mem_insert_iff.mp hp with rfl | hp
  · convert hmodel (1 / 2) (by norm_num) (by norm_num) using 1
    norm_num
  · obtain rfl := mem_singleton_iff.mp hp
    convert hmodel 1 zero_lt_one le_rfl using 1
    norm_num

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
