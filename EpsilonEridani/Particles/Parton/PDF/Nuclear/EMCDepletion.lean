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
  weight (fun _ => 1 - t) (momentMatchedExponentTwoModelPdf _) +
    weight (fun _ => t) (modelPdf _ 0 1)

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
def emcDepletionModel (nuc : Nucleus) (t : ℝ) : NuclearPdf nuc (Species LightFlavor) where
  perNucleon s x Q2 :=
    (Ioc (0 : ℝ) 1).indicator (fun y => weight (emcWeight nuc) (emcShape t) s y Q2) x
  perNucleon_eq_zero_of_notMem _ x _ hx :=
    indicator_of_notMem
      (fun hy : x ∈ Ioc (0 : ℝ) 1 => hx ⟨hy.1, hy.2.trans nuc.one_le_cast_massNumber⟩) _

private lemma emcModel_apply (nuc : Nucleus) (t : ℝ) (s : Species LightFlavor) (x Q2 : ℝ) :
    (emcDepletionModel nuc t).perNucleon s x Q2 =
      (Ioc (0 : ℝ) 1).indicator (fun y => emcWeight nuc s * emcShape t s y Q2) x :=
  (rfl)

/-- On `(0, 1]` the model is the weighted interpolation of the two polynomial shapes.
Outside this interval every species vanishes. -/
theorem perNucleon_emcDepletionModel (nuc : Nucleus) (t : ℝ) (s : Species LightFlavor)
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
    simp only [emcShape, Pi.add_apply, weight_apply,
      momentMatchedExponentTwoModelPdf_apply_of_mem_Icc _ hx',
      modelPdf_apply_of_mem_Icc _ _ _ hx', pow_zero, pow_one, one_mul, emcWeight]
    cases s with
    | quark i => cases i <;> rfl
    | antiquark => rfl
    | gluon => rfl
  · simp [hx]

/-- All species of the interpolated model have nonnegative density. -/
theorem perNucleon_emcDepletionModel_nonneg (nuc : Nucleus) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (s : Species LightFlavor) (x Q2 : ℝ) : 0 ≤ (emcDepletionModel nuc t).perNucleon s x Q2 := by
  rw [emcModel_apply]
  refine indicator_apply_nonneg fun hx => mul_nonneg (emcWeight_nonneg nuc s) ?_
  have h := (assumptions_momentMatchedExponentTwoModelPdf (Species LightFlavor)).weight
    (w := fun _ => 1 - t) (fun _ => sub_nonneg.mpr ht.2)
  exact (h.add ((assumptions_modelPdf _ 0 1).weight fun _ => ht.1)).nonneg s x Q2 hx.1.le hx.2

private lemma emcShape_regular (t : ℝ) : Regularity (emcShape t) := by
  exact ((assumptions_momentMatchedExponentTwoModelPdf _).regularity.weight _).add
    ((regularity_modelPdf _ 0 1).weight _)

private lemma emcShape_mellinMoment (t : ℝ) {k : ℕ} (hk : k ≤ 1)
    (s : Species LightFlavor) (Q2 : ℝ) :
    mellinMoment (emcShape t) k s Q2 = ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 2)⁻¹ := by
  have hquad := (assumptions_momentMatchedExponentTwoModelPdf (Species LightFlavor)).regularity
  have hlin := regularity_modelPdf (Species LightFlavor) 0 1
  rw [emcShape, mellinMoment_add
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
theorem integrable_pow_mul_perNucleon_emcDepletionModel (nuc : Nucleus) (t : ℝ)
    (k : ℕ) (s : Species LightFlavor) (Q2 : ℝ) :
    Integrable (fun x => x ^ k * (emcDepletionModel nuc t).perNucleon s x Q2) := by
  rw [emcModel_momentIntegrand]
  exact (((emcShape_regular t).weight (emcWeight nuc)).momentIntegrable k s Q2).indicator
    measurableSet_Ioc

private lemma emcModel_integral_moment (nuc : Nucleus) (t : ℝ) (k : ℕ)
    (s : Species LightFlavor) (Q2 : ℝ) :
    (∫ x in (0 : ℝ)..nuc.massNumber, x ^ k * (emcDepletionModel nuc t).perNucleon s x Q2) =
      emcWeight nuc s * mellinMoment (emcShape t) k s Q2 := by
  rw [emcModel_momentIntegrand, intervalIntegral.integral_of_le (by positivity),
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_right nuc.one_le_cast_massNumber),
    ← intervalIntegral.integral_of_le zero_le_one, ← mellinMoment_eq_intervalIntegral,
    mellinMoment_weight]

private lemma emcModel_valenceDensity (nuc : Nucleus) (t : ℝ) (i : LightFlavor) (Q2 : ℝ) :
    valenceDensity (emcDepletionModel nuc t).perNucleon i Q2 =
      fun x => (emcDepletionModel nuc t).perNucleon (.quark i) x Q2 := by
  funext x
  simp [valenceDensity_apply, emcModel_apply nuc t (.antiquark i), emcWeight]

private lemma emcModel_numberSumRule (nuc : Nucleus) (t : ℝ) (i : LightFlavor) (Q2 : ℝ) :
    (emcDepletionModel nuc t).NumberSumRule i Q2 (emcWeight nuc (.quark i) / 2) := by
  rw [numberSumRule_iff, valenceNumber_def, emcModel_valenceDensity]
  constructor
  · have h := integrable_pow_mul_perNucleon_emcDepletionModel nuc t 0 (.quark i) Q2
    simpa only [pow_zero, one_mul] using h.intervalIntegrable (a := (0 : ℝ)) (b := ↑nuc.massNumber)
  · simpa only [pow_zero, one_mul, Nat.cast_zero, zero_add, inv_one, div_eq_mul_inv] using
      (emcModel_integral_moment nuc t 0 (.quark i) Q2).trans
        (by rw [emcShape_mellinMoment t (by decide : 0 ≤ 1)]; norm_num)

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
    _ = ∑ s, emcWeight nuc s * ((1 : ℝ) / 6) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simpa only [pow_one] using (emcModel_integral_moment nuc t 1 s Q2).trans
        (by rw [emcShape_mellinMoment t (le_refl 1)]; norm_num)
    _ = 1 := by
      simp only [Species.sum_univ, LightFlavor.sum_univ, emcWeight, zero_mul, add_zero]
      linarith [nuc.upValenceCount_add_downValenceCount]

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
theorem modificationRatio_emcDepletionModel (nuc : Nucleus) (t Q2 : ℝ)
    {i : LightFlavor} (hi : i = .u ∨ i = .d) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (emcDepletionModel nuc t).modificationRatio (emcDepletionModel nuc 0).perNucleon
      (.quark i) x Q2 = 1 - t + t * (3 / (2 * (1 - x) * (1 + 5 * x))) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
  rw [modificationRatio_def, emcModel_apply, emcModel_apply]
  simp only [indicator_of_mem (Ioo_subset_Ioc_self hx), emcShape, Pi.add_apply, weight_apply,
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
  rw [modificationRatio_emcDepletionModel nuc t Q2 hi hx']
  have hlt : 3 / (2 * (1 - x) * (1 + 5 * x)) < 1 := by
    rwa [div_lt_iff₀ (by linarith), one_mul]
  linarith [mul_lt_mul_of_pos_left hlt ht]

/-- The up and down modification ratios attain their minimum at `x = 2/5`, where the
depletion has depth `t/6` for `0 < t ≤ 1`. -/
theorem isLeast_modificationRatio_emcDepletionModel (nuc : Nucleus) {t : ℝ} (ht : 0 ≤ t)
    (Q2 : ℝ) {i : LightFlavor} (hi : i = .u ∨ i = .d) :
    IsLeast ((fun x => (emcDepletionModel nuc t).modificationRatio
      (emcDepletionModel nuc 0).perNucleon (.quark i) x Q2) '' Ioo (0 : ℝ) 1) (1 - t / 6) := by
  constructor
  · have hx : (2 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
    refine ⟨2 / 5, hx, ?_⟩
    simp only [modificationRatio_emcDepletionModel nuc t Q2 hi hx]
    norm_num
    ring
  · rintro _ ⟨x, hx, rfl⟩
    simp only [modificationRatio_emcDepletionModel nuc t Q2 hi hx]
    have hden : 0 < 2 * (1 - x) * (1 + 5 * x) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (by linarith [hx.1])
    have hmax : 2 * (1 - x) * (1 + 5 * x) ≤ 18 / 5 := by
      nlinarith [sq_nonneg (x - 2 / 5)]
    have hquot : 5 / 6 ≤ 3 / (2 * (1 - x) * (1 + 5 * x)) := by
      rw [le_div_iff₀ hden]
      linarith
    linarith [mul_le_mul_of_nonneg_left hquot ht]

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
