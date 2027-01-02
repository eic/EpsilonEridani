/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Topology.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Photon-mass regularised radial soft emission

The angular integral of an eikonal contraction at photon speed `v` enters the energy
integral with radial weight `v A(v)`. At fixed massive external momenta, the angular
average is Lipschitz up to the null endpoint. This isolates the radial argument shared
by the charged-line self terms and the interference terms of soft emission.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Set MeasureTheory intervalIntegral Filter
open scoped NNReal Topology

/-- The speed of a photon of mass `λ` at energy ratio `r = ω/λ ≥ 1`. -/
def massivePhotonSpeed (r : ℝ) : ℝ :=
  Real.sqrt (1 - r⁻¹ ^ 2)

lemma massivePhotonSpeed_def (r : ℝ) :
    massivePhotonSpeed r = Real.sqrt (1 - r⁻¹ ^ 2) := (rfl)

lemma massivePhotonSpeed_nonneg (r : ℝ) : 0 ≤ massivePhotonSpeed r :=
  Real.sqrt_nonneg _

/-- At and above the photon mass threshold, the squared speed is one minus the squared
mass-to-energy ratio. -/
lemma massivePhotonSpeed_sq {r : ℝ} (hr : 1 ≤ r) :
    massivePhotonSpeed r ^ 2 = 1 - r⁻¹ ^ 2 := by
  rw [massivePhotonSpeed_def]
  apply Real.sq_sqrt_one_sub_sq
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ (hr.trans (le_abs_self r))

/-- At photon momentum `k` and energy `√(λ² + k²)` the photon speed is the ratio of momentum to
energy. -/
lemma massivePhotonSpeed_sqrt_div {lam k : ℝ} (hlam : lam ≠ 0) (hk : 0 ≤ k) :
    massivePhotonSpeed (√(lam ^ 2 + k ^ 2) / lam) = k / √(lam ^ 2 + k ^ 2) := by
  have hE : 0 < lam ^ 2 + k ^ 2 := by positivity
  rw [massivePhotonSpeed_def, inv_div, div_pow, Real.sq_sqrt hE.le, one_sub_div hE.ne',
    add_sub_cancel_left, Real.sqrt_div (sq_nonneg k), Real.sqrt_sq hk]

@[simp] lemma massivePhotonSpeed_one : massivePhotonSpeed 1 = 0 := by
  simp [massivePhotonSpeed_def]

/-- The regulated photon speed lies in the causal interval of the angular average. -/
lemma massivePhotonSpeed_mem_Icc (r : ℝ) :
    massivePhotonSpeed r ∈ Icc (0 : ℝ) 1 :=
  ⟨massivePhotonSpeed_nonneg r,
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))⟩

/-- The soft-real phase-space weight in the energy ratio `r = ω/λ` for a photon of mass `λ`.
The speed `√(1 - r⁻²)` multiplies the angular average because the radial phase-space measure
`|ℓ| dω` is `ω v dω`. -/
def softRadialWeight (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  massivePhotonSpeed r * A (massivePhotonSpeed r)

lemma softRadialWeight_def (A : ℝ → ℝ) (r : ℝ) : softRadialWeight A r =
    massivePhotonSpeed r * A (massivePhotonSpeed r) := (rfl)

@[simp] lemma softRadialWeight_one (A : ℝ → ℝ) : softRadialWeight A 1 = 0 := by
  simp [softRadialWeight_def]

/-- The soft weight is continuous from the massive-photon threshold to arbitrarily high energy
ratios. -/
theorem continuousOn_softRadialWeight {A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) :
    ContinuousOn (softRadialWeight A) (Ici 1) := by
  have hv : ContinuousOn massivePhotonSpeed (Ici 1) := by
    unfold massivePhotonSpeed
    apply ContinuousOn.sqrt
    refine continuousOn_const.sub ((continuousOn_id.inv₀ fun r hr => ?_).pow 2)
    exact ne_of_gt (zero_lt_one.trans_le (mem_Ici.mp hr))
  unfold softRadialWeight
  exact hv.mul (hA.comp hv fun r _ => massivePhotonSpeed_mem_Icc r)

/-- The radial soft-emission integrand is continuous above and at the photon threshold. -/
theorem continuousOn_softRadialWeight_div {A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) :
    ContinuousOn (fun r => softRadialWeight A r / r) (Ici 1) :=
  (continuousOn_softRadialWeight hA).div continuousOn_id
    fun _ hr => ne_of_gt (zero_lt_one.trans_le (mem_Ici.mp hr))

/-- The difference between the massive-photon weight and its null limit is bounded by an
inverse-square power of the energy ratio, for a Lipschitz angular average. -/
theorem exists_abs_softRadialWeight_sub_le {A : ℝ → ℝ} {K : ℝ≥0}
    (hA : LipschitzOnWith K A (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1,
      |softRadialWeight A r - A 1| ≤ C * r⁻¹ ^ 2 := by
  refine ⟨K + |A 1|, by positivity, fun r hr => ?_⟩
  let v := massivePhotonSpeed r
  have hv₀ : 0 ≤ v := massivePhotonSpeed_nonneg r
  have hv₁ : v ≤ 1 := (massivePhotonSpeed_mem_Icc r).2
  have hvsq : v ^ 2 = 1 - r⁻¹ ^ 2 := massivePhotonSpeed_sq hr
  have hvsub : 1 - v ≤ r⁻¹ ^ 2 := by nlinarith [mul_nonneg hv₀ (sub_nonneg.mpr hv₁)]
  have hdist := hA.dist_le_mul v (massivePhotonSpeed_mem_Icc r) 1 (by norm_num)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv₁), neg_sub] at hdist
  rw [softRadialWeight_def]
  -- Split the error into the change in angular weight and the radial phase-space factor.
  calc
    |v * A v - A 1| =
        |v * (A v - A 1) +
          (v - 1) * A 1| := by
      congr 1
      ring
    _ ≤ |v * (A v - A 1)| +
          |(v - 1) * A 1| := abs_add_le ..
    _ ≤ (K + |A 1|) * (1 - v) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv₀, abs_of_nonpos (sub_nonpos.mpr hv₁), neg_sub]
      calc
        _ ≤ |A v - A 1| +
            (1 - v) * |A 1| := by
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg _) hv₁
        _ ≤ _ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hvsub (by positivity)

/-- The reduced soft-real energy integral for an angular average `A`, photon mass `λ` and
soft cutoff `ω₀`. Energy is measured in units of the regulator mass, in the physical
region `0 < λ ≤ ω₀`. -/
def softRadialIntegral (A : ℝ → ℝ) (lam ω₀ : ℝ) : ℝ :=
  ∫ r in 1..ω₀ / lam, softRadialWeight A r / r

lemma softRadialIntegral_def (A : ℝ → ℝ) (lam ω₀ : ℝ) :
    softRadialIntegral A lam ω₀ = ∫ r in 1..ω₀ / lam, softRadialWeight A r / r := (rfl)

@[simp] lemma softRadialIntegral_zero (lam ω₀ : ℝ) :
    softRadialIntegral 0 lam ω₀ = 0 := by
  simp [softRadialIntegral_def, softRadialWeight_def]

@[simp] lemma softRadialIntegral_self (A : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    softRadialIntegral A lam lam = 0 := by
  simp [softRadialIntegral_def, hlam]

/-- The same integral in photon energy rather than energy in units of the regulator mass. -/
theorem softRadialIntegral_eq_integral_energy (A : ℝ → ℝ) {lam ω₀ : ℝ} (hlam : lam ≠ 0) :
    softRadialIntegral A lam ω₀ = ∫ ω in lam..ω₀, softRadialWeight A (ω / lam) / ω := by
  rw [softRadialIntegral_def]
  symm
  calc
    _ = ∫ ω in lam..ω₀, lam⁻¹ * (softRadialWeight A (ω / lam) / (ω / lam)) := by
      apply integral_congr
      intro ω _
      by_cases hω : ω = 0
      · simp [hω]
      · field_simp
    _ = lam⁻¹ * ∫ ω in lam..ω₀, (fun r => softRadialWeight A r / r) (ω / lam) :=
      intervalIntegral.integral_const_mul ..
    _ = _ := by
      simpa only [smul_eq_mul, div_self hlam] using
        inv_smul_integral_comp_div (f := fun r => softRadialWeight A r / r)
          (a := lam) (b := ω₀) lam

/-- The same integral in the magnitude `k` of the photon momentum, at energy `E = √(λ² + k²)`. The
photon speed is `k / E`, and `k² / E³` is the phase-space factor `k² / E` times the `1 / E²` of the
squared eikonal current. -/
theorem softRadialIntegral_eq_integral_momentum (A : ℝ → ℝ) {lam ω₀ : ℝ}
    (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    softRadialIntegral A lam ω₀ = ∫ k in 0..√(ω₀ ^ 2 - lam ^ 2),
      k ^ 2 * (A (k / √(lam ^ 2 + k ^ 2)) / √(lam ^ 2 + k ^ 2) ^ 3) := by
  let E : ℝ → ℝ := fun k => √(lam ^ 2 + k ^ 2)
  have hE (k : ℝ) : 0 < E k := Real.sqrt_pos.2 (by positivity)
  have hderiv (k : ℝ) : HasDerivAt (fun k => E k / lam) (k / (E k * lam)) k := by
    simpa only [E, add_comm, div_div] using
      (Real.hasDerivAt_sqrt_sq_add (p := lam ^ 2) k (by positivity)).div_const lam
  -- Substitute the energy in units of the photon mass, `r = E / λ`.
  have h := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := √(ω₀ ^ 2 - lam ^ 2))
    (f := fun k => E k / lam) (f' := fun k => k / (E k * lam))
    (g := fun r => softRadialWeight A r / r)
    (by fun_prop) (fun k _ => hderiv k) fun k hk => by
      rw [min_eq_left (Real.sqrt_nonneg _)] at hk
      exact div_nonneg hk.1.le (mul_pos (hE k) hlam).le
  have h0 : E 0 / lam = 1 := by simp [E, Real.sqrt_sq hlam.le, hlam.ne']
  have h1 : E √(ω₀ ^ 2 - lam ^ 2) / lam = ω₀ / lam := by
    simp only [E]
    rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (hlam.le.trans hcut)]
  rw [h0, h1] at h
  rw [softRadialIntegral_def, ← h]
  refine integral_congr fun k hk => ?_
  rw [uIcc_of_le (Real.sqrt_nonneg _)] at hk
  have hE' := (hE k).ne'
  simp only [E] at hE' ⊢
  simp only [Function.comp_apply, softRadialWeight_def, massivePhotonSpeed_sqrt_div hlam.ne' hk.1]
  field_simp

/-- The soft radial integral is unchanged when the angular averages agree at causal speeds. -/
theorem softRadialIntegral_congr {A B : ℝ → ℝ} (h : EqOn A B (Icc 0 1))
    (lam ω₀ : ℝ) : softRadialIntegral A lam ω₀ = softRadialIntegral B lam ω₀ := by
  rw [softRadialIntegral_def, softRadialIntegral_def]
  apply integral_congr
  intro r _
  simp only [softRadialWeight_def, h (massivePhotonSpeed_mem_Icc r)]

/-- The radial integral adds the angular averages of two contributions. -/
theorem softRadialIntegral_add {A B : ℝ → ℝ} {lam ω₀ : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hcut : 1 ≤ ω₀ / lam) :
    softRadialIntegral (A + B) lam ω₀ =
      softRadialIntegral A lam ω₀ + softRadialIntegral B lam ω₀ := by
  have hi (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) :
      IntervalIntegrable (fun r => softRadialWeight F r / r) volume 1 (ω₀ / lam) :=
    ContinuousOn.intervalIntegrable_of_Icc hcut
      ((continuousOn_softRadialWeight_div hF).mono fun _ hr => hr.1)
  simp only [softRadialIntegral_def, ← intervalIntegral.integral_add (hi A hA) (hi B hB)]
  apply integral_congr
  intro r _
  simp only [softRadialWeight_def, Pi.add_apply]
  ring

/-- Overall charge and coupling factors commute with the radial integration. -/
theorem softRadialIntegral_const_mul (A : ℝ → ℝ) (c lam ω₀ : ℝ) :
    softRadialIntegral (fun v => c * A v) lam ω₀ = c * softRadialIntegral A lam ω₀ := by
  simp only [softRadialIntegral_def, ← intervalIntegral.integral_const_mul]
  apply integral_congr
  intro r _
  simp only [softRadialWeight_def]
  ring

private lemma norm_softRadialWeight_sub_div_le {A : ℝ → ℝ} {C r : ℝ} (hr : 0 < r)
    (h : |softRadialWeight A r - A 1| ≤ C * r⁻¹ ^ 2) :
    ‖(softRadialWeight A r - A 1) / r‖ ≤ C * r ^ (-3 : ℝ) := by
  have hpow : r ^ (-3 : ℝ) = r⁻¹ ^ 3 := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, hpow]
  calc
    |softRadialWeight A r - A 1| / r ≤
        C * r⁻¹ ^ 2 / r := div_le_div_of_nonneg_right h hr.le
    _ = C * r⁻¹ ^ 3 := by ring

/-- After subtracting the null angular coefficient, the radial integrand is absolutely
integrable even up to infinite energy ratio. -/
theorem integrableOn_softRadialWeight_sub_div {A : ℝ → ℝ} {K : ℝ≥0}
    (hA : LipschitzOnWith K A (Icc 0 1)) :
    IntegrableOn (fun r => (softRadialWeight A r - A 1) / r)
      (Ioi 1) := by
  obtain ⟨C, -, hbound⟩ := exists_abs_softRadialWeight_sub_le hA
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -3) (c := 1)
    (by norm_num) (by norm_num)).const_mul C
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (s := Ioi 1) ?_ measurableSet_Ioi
    simp only [sub_div]
    exact ((continuousOn_softRadialWeight_div hA.continuousOn).mono Ioi_subset_Ici_self).sub
      (continuousOn_const.div continuousOn_id fun r hr =>
        ne_of_gt (zero_lt_one.trans (mem_Ioi.mp hr)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_softRadialWeight_sub_div_le (zero_lt_one.trans (mem_Ioi.mp hr))
      (hbound r (mem_Ioi.mp hr).le)

/-- Subtracting the logarithm from the regulated soft-real integral amounts to subtracting
the null angular average inside the radial integration. -/
theorem softRadialIntegral_sub_log_eq_integral {A : ℝ → ℝ} {lam ω₀ : ℝ}
    (hA : ContinuousOn A (Icc 0 1))
    (hlam : 1 ≤ ω₀ / lam) :
    softRadialIntegral A lam ω₀ - A 1 * Real.log (ω₀ / lam) =
      ∫ r in 1..ω₀ / lam, (softRadialWeight A r - A 1) / r := by
  have hi : IntervalIntegrable (fun r => softRadialWeight A r / r) volume 1 (ω₀ / lam) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlam
    have hsub : Icc (1 : ℝ) (ω₀ / lam) ⊆ Ici 1 := fun _ hr => hr.1
    exact (continuousOn_softRadialWeight_div hA).mono hsub
  have hj : IntervalIntegrable (fun r : ℝ => A 1 * r⁻¹)
      volume 1 (ω₀ / lam) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlam
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr =>
      ne_of_gt (zero_lt_one.trans_le hr.1))
  have hlog : (∫ r in 1..ω₀ / lam, r⁻¹) = Real.log (ω₀ / lam) := by
    simpa using integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hlam)
  rw [softRadialIntegral_def, ← hlog, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi hj]
  apply integral_congr
  intro r _
  ring

/-- The finite remainder of the reduced soft-real integral after subtracting the infrared
logarithm, for a Lipschitz angular average `A`. -/
def softRadialRemainder (A : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi 1, (softRadialWeight A r - A 1) / r

lemma softRadialRemainder_def (A : ℝ → ℝ) :
    softRadialRemainder A =
      ∫ r in Ioi 1, (softRadialWeight A r - A 1) / r := (rfl)

/-- The finite remainder depends only on the angular average at causal speeds. -/
theorem softRadialRemainder_congr {A B : ℝ → ℝ} (h : EqOn A B (Icc 0 1)) :
    softRadialRemainder A = softRadialRemainder B := by
  rw [softRadialRemainder_def, softRadialRemainder_def]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [softRadialWeight_def, h (massivePhotonSpeed_mem_Icc r),
    h (by norm_num : (1 : ℝ) ∈ Icc 0 1)]

/-- The finite remainder is additive when both subtracted radial integrands are integrable. -/
theorem softRadialRemainder_add {A B : ℝ → ℝ}
    (hA : IntegrableOn (fun r => (softRadialWeight A r - A 1) / r) (Ioi 1))
    (hB : IntegrableOn (fun r => (softRadialWeight B r - B 1) / r) (Ioi 1)) :
    softRadialRemainder (A + B) = softRadialRemainder A + softRadialRemainder B := by
  simp only [softRadialRemainder_def, ← MeasureTheory.integral_add hA hB]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [softRadialWeight_def, Pi.add_apply]
  ring

/-- Overall charge and coupling factors commute with the finite radial remainder. -/
theorem softRadialRemainder_const_mul (A : ℝ → ℝ) (c : ℝ) :
    softRadialRemainder (fun v => c * A v) = c * softRadialRemainder A := by
  simp only [softRadialRemainder_def, ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [softRadialWeight_def]
  ring

@[simp] lemma softRadialRemainder_zero : softRadialRemainder 0 = 0 := by
  simp [softRadialRemainder_def, softRadialWeight_def]

/-- The soft-real integral at fixed positive cutoff has a finite remainder after subtracting
its infrared logarithm, whose coefficient is the null angular average. The remainder is the
integral of the subtracted radial weight over energy ratios greater than one. -/
theorem tendsto_softRadialIntegral_sub_log {A : ℝ → ℝ} {K : ℝ≥0} {ω₀ : ℝ}
    (hA : LipschitzOnWith K A (Icc 0 1)) (hω : 0 < ω₀) :
    Tendsto (fun lam => softRadialIntegral A lam ω₀ -
      A 1 * Real.log (ω₀ / lam)) (𝓝[>] 0)
      (𝓝 (softRadialRemainder A)) := by
  have ht := tendsto_const_div_nhdsGT_zero_atTop hω
  refine (intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_softRadialWeight_sub_div hA) ht).congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with lam hlam
  exact (softRadialIntegral_sub_log_eq_integral hA.continuousOn hlam).symm

/-- A virtual correction `V` whose infrared logarithm is opposite to that of `c` times the soft-real
integral has a finite sum with it. The limit depends on the soft cutoff through the logarithm
of `ω₀`. -/
theorem tendsto_add_softRadialIntegral_of_tendsto_add_log {A V : ℝ → ℝ} {K : ℝ≥0} {c F ω₀ : ℝ}
    (hA : LipschitzOnWith K A (Icc 0 1))
    (hV : Tendsto (fun lam => V lam + c * A 1 * Real.log lam⁻¹) (𝓝[>] 0) (𝓝 F)) (hω : 0 < ω₀) :
    Tendsto (fun lam => V lam + c * softRadialIntegral A lam ω₀) (𝓝[>] 0)
      (𝓝 (F + c * (softRadialRemainder A + A 1 * Real.log ω₀))) := by
  refine (hV.add (((tendsto_softRadialIntegral_sub_log hA hω).add_const
    (A 1 * Real.log ω₀)).const_mul c)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [Real.log_div hω.ne' hlam.ne', Real.log_inv]
  ring

/-- A positive null angular coefficient gives a divergent soft-real integral as the
photon mass tends to zero at fixed positive cutoff. -/
theorem tendsto_softRadialIntegral_nhdsGT_zero_atTop {A : ℝ → ℝ} {K : ℝ≥0} {ω₀ : ℝ}
    (hA : LipschitzOnWith K A (Icc 0 1)) (hpos : 0 < A 1) (hω : 0 < ω₀) :
    Tendsto (fun lam => softRadialIntegral A lam ω₀) (𝓝[>] 0) atTop := by
  have ht := tendsto_const_div_nhdsGT_zero_atTop hω
  have hlog := (Real.tendsto_log_atTop.comp ht).const_mul_atTop hpos
  have hrem := tendsto_softRadialIntegral_sub_log hA hω
  exact (hlog.atTop_add hrem).congr (fun _ => by
    simp only [Function.comp_apply]
    ring)

/-- The error in the logarithm-plus-finite-remainder formula is of order `(λ/ω₀)²`, with a
constant depending only on the angular average. -/
theorem exists_abs_softRadialIntegral_sub_log_sub_le {A : ℝ → ℝ} {K : ℝ≥0}
    (hA : LipschitzOnWith K A (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam ω₀ : ℝ}, 0 < lam → lam ≤ ω₀ →
      |softRadialIntegral A lam ω₀ - A 1 * Real.log (ω₀ / lam) -
        softRadialRemainder A| ≤
        C * (lam / ω₀) ^ 2 / 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_softRadialWeight_sub_le hA
  refine ⟨C, hC, fun {lam ω₀} hlam hcut => ?_⟩
  have hcut' : 1 ≤ ω₀ / lam := (one_le_div hlam).2 hcut
  have hpos : 0 < ω₀ / lam := zero_lt_one.trans_le hcut'
  have hi := integrableOn_softRadialWeight_sub_div hA
  rw [softRadialIntegral_sub_log_eq_integral hA.continuousOn hcut', softRadialRemainder_def,
    ← integral_Ioi_sub_Ioi hi hcut']
  rw [sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
  have hdom := (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hpos).const_mul C
  calc
    _ ≤ ∫ r in Ioi (ω₀ / lam), C * r ^ (-3 : ℝ) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hdom
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact norm_softRadialWeight_sub_div_le (hpos.trans (mem_Ioi.mp hr))
        (hbound r (hcut'.trans (mem_Ioi.mp hr).le))
    _ = C * (lam / ω₀) ^ 2 / 2 := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hpos]
      have hpow : (ω₀ / lam) ^ ((-3 : ℝ) + 1) = (lam / ω₀) ^ 2 := by
        have hexp : (-3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg hpos.le,
          Real.rpow_ofNat, ← inv_pow, inv_div]
      rw [hpow]
      ring

end EpsilonEridani.QFT.Scattering.DIS.Corrections
