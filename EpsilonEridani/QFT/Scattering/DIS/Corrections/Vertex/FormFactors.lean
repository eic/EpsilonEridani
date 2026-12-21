/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.Triangle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Photon-mass limits of the one-loop lepton form factors

We use the on-shell-renormalised Feynman-parameter representation of the one-loop QED
vertex (Peskin and Schroeder, *An Introduction to Quantum Field Theory*, §§6.3–6.4).
Writing `s = x+y`, `t = x/(x+y)` and `z = 1-s`, the Pauli numerator is
`2m² z(1-z)` and the Dirac numerator is `m²(1-4z+z²) - Q²(1-x)(1-y)`.
The measure in square coordinates includes the Jacobian `s`.

The Dirac numerator has constant term `-(2m²+Q²)` in `s`. Extracting this term yields
the scalar triangle, whose infrared logarithm was evaluated in `Vertex.Triangle`.
The remaining rational terms have a factor `s²` after including the Jacobian, and the
logarithmic term is the logarithm of the ratio of denominators at zero and nonzero
transfer. Both admit dominated convergence at fixed nonzero lepton mass.
The Dirac correction uses subtraction at zero transfer (Thomson renormalisation).
These results concern the scalar parameter representation of the form factors.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

-- The square variables are ordered as (t,s); the boundary s = 0 has measure zero.
local notation "μsq" =>
  Measure.prod (Measure.restrict volume (Ioc (0 : ℝ) 1))
    (Measure.restrict volume (Ioc (0 : ℝ) 1))

/-- A triangle integral with a numerator vanishing at least quadratically in `s`, including
 the Jacobian. `P` is the residual numerator on the square. -/
def vertexRegularIntegral (m Q2 lam : ℝ) (P : ℝ × ℝ → ℝ) : ℝ :=
  ∫ u, u.2 ^ 2 * P u / vertexDenominator m Q2 lam u ∂μsq

lemma vertexRegularIntegral_def (m Q2 lam : ℝ) (P : ℝ × ℝ → ℝ) :
    vertexRegularIntegral m Q2 lam P =
      ∫ u, u.2 ^ 2 * P u / vertexDenominator m Q2 lam u ∂μsq := (rfl)

/-- At zero photon mass the quadratic numerator cancels the denominator's radial factor
almost everywhere. -/
theorem vertexRegularIntegral_zero_regulator (m Q2 : ℝ) (P : ℝ × ℝ → ℝ) :
    vertexRegularIntegral m Q2 0 P =
      ∫ u, P u / vertexParameterMassSq m Q2 u.1 ∂μsq := by
  rw [vertexRegularIntegral_def]
  apply MeasureTheory.integral_congr_ae
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
  rw [vertexDenominator_zero_regulator, mul_comm (u.2 ^ 2) (P u)]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hu.2.1.ne')

/-- Continuous residual numerators give infrared-finite triangle integrals. -/
theorem tendsto_vertexRegularIntegral {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2)
    {P : ℝ × ℝ → ℝ} (hP : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    Tendsto (fun lam => vertexRegularIntegral m Q2 lam P) (𝓝[>] 0)
      (𝓝 (vertexRegularIntegral m Q2 0 P)) := by
  simp only [vertexRegularIntegral_def]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).bddAbove_image hP.norm
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => C / m ^ 2)
  · have hPm : AEStronglyMeasurable P μsq := by
      rw [Measure.prod_restrict]
      exact hP.aestronglyMeasurable_of_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        (measurableSet_Ioc.prod measurableSet_Ioc)
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine Eventually.of_forall fun lam => ?_
    have hd : Measurable (vertexDenominator m Q2 lam) :=
      ((continuous_vertexDenominator m Q2).comp
      (continuous_const.prodMk continuous_id)).measurable
    exact ((Measurable.aemeasurable (by fun_prop : Measurable fun u : ℝ × ℝ => u.2 ^ 2)).mul
      hPm.aemeasurable |>.div hd.aemeasurable).aestronglyMeasurable
  · refine Eventually.of_forall fun lam => ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
    have hu' : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioc_subset_Icc_self hu.1, Ioc_subset_Icc_self hu.2⟩
    have hd := vertexDenominator_pos hm hQ (lam := lam)
      ⟨Ioc_subset_Icc_self hu.1, hu.2⟩
    have hmul := sq_mul_sq_le_vertexDenominator (m := m) (lam := lam) hQ hu'
    have hp : ‖P u‖ ≤ C := hC (mem_image_of_mem _ hu')
    rw [norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hd.le]
    calc
      _ ≤ u.2 ^ 2 * ‖P u‖ / (m ^ 2 * u.2 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_pos hu.2.1)) hmul
      _ = ‖P u‖ / m ^ 2 := by field_simp [hm, hu.2.1.ne']
      _ ≤ C / m ^ 2 := div_le_div_of_nonneg_right hp (sq_nonneg _)
  · exact integrable_const _
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
    have hc : ContinuousAt (fun lam => u.2 ^ 2 * P u / vertexDenominator m Q2 lam u) 0 :=
      continuousAt_const.div
        ((continuous_vertexDenominator m Q2).comp
          (continuous_id.prodMk continuous_const)).continuousAt
        (vertexDenominator_pos hm hQ ⟨Ioc_subset_Icc_self hu.1, hu.2⟩).ne'
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The logarithmic term of the Dirac form factor after the subtraction at zero transfer. -/
def vertexLogIntegral (m Q2 lam : ℝ) : ℝ :=
  ∫ u, u.2 * Real.log (vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u) ∂μsq

lemma vertexLogIntegral_def (m Q2 lam : ℝ) : vertexLogIntegral m Q2 lam =
    ∫ u, u.2 * Real.log (vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u) ∂μsq := (rfl)

@[simp] lemma vertexLogIntegral_zero_transfer (m lam : ℝ) : vertexLogIntegral m 0 lam = 0 := by
  simp [vertexLogIntegral_def]

private lemma vertexDenominator_ratio_bounds {m Q2 lam : ℝ} {u : ℝ × ℝ} (hm : m ≠ 0)
    (hQ : 0 ≤ Q2) (hu : u ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    m ^ 2 / (m ^ 2 + Q2) ≤ vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u ∧
    vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u ≤ 1 := by
  have hd := vertexDenominator_pos hm hQ (lam := lam)
      ⟨Ioc_subset_Icc_self hu.1, hu.2⟩
  have hA : vertexParameterMassSq m Q2 u.1 ≤ m ^ 2 + Q2 := by
    rw [vertexParameterMassSq_def]
    have h₁ : u.1 * (1 - u.1) ≤ 1 := by nlinarith [sq_nonneg u.1, hu.1.2]
    linarith [mul_le_mul_of_nonneg_left h₁ hQ]
  have hle : vertexDenominator m Q2 lam u ≤
      (m ^ 2 + Q2) * u.2 ^ 2 + lam ^ 2 * (1 - u.2) := by
    rw [vertexDenominator_def]
    gcongr
  constructor
  · rw [div_le_div_iff₀ (by positivity) hd, vertexDenominator_def m 0,
      vertexParameterMassSq_zero_transfer]
    nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg m),
      mul_nonneg hQ (mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hu.2.2))]
  · rw [div_le_one hd, vertexDenominator_def m 0, vertexParameterMassSq_zero_transfer,
      vertexDenominator_def]
    gcongr
    exact sq_le_vertexParameterMassSq hQ (Ioc_subset_Icc_self hu.1)

/-- The subtracted logarithmic term of the Dirac form factor is infrared finite. -/
theorem tendsto_vertexLogIntegral {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    Tendsto (vertexLogIntegral m Q2) (𝓝[>] 0) (𝓝 (vertexLogIntegral m Q2 0)) := by
  simp only [vertexLogIntegral_def]
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => -Real.log (m ^ 2 / (m ^ 2 + Q2)))
  · refine Eventually.of_forall fun lam => ?_
    have hcont (q : ℝ) : Continuous (vertexDenominator m q lam) :=
      (continuous_vertexDenominator m q).comp (continuous_const.prodMk continuous_id)
    exact (Measurable.mul (by fun_prop) (Real.measurable_log.comp
      ((hcont 0).measurable.div (hcont Q2).measurable))).aestronglyMeasurable
  · refine Eventually.of_forall fun lam => ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
    obtain ⟨hl, hr⟩ := vertexDenominator_ratio_bounds hm hQ (lam := lam) hu
    have hpos : 0 < m ^ 2 / (m ^ 2 + Q2) := by positivity
    have hlog := Real.log_le_log hpos hl
    have hlog₀ := Real.log_nonpos (hpos.le.trans hl) hr
    rw [norm_mul, Real.norm_of_nonneg hu.2.1.le, Real.norm_of_nonpos hlog₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2.2) (neg_nonneg.mpr hlog₀)]
  · exact integrable_const _
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
    have hcont (q : ℝ) : Continuous (fun lam => vertexDenominator m q lam u) :=
      (continuous_vertexDenominator m q).comp (continuous_id.prodMk continuous_const)
    have h₀ := (hcont 0).continuousAt (x := (0 : ℝ))
    have hQ' := (hcont Q2).continuousAt (x := (0 : ℝ))
    have hd := vertexDenominator_pos hm hQ (lam := 0) ⟨Ioc_subset_Icc_self hu.1, hu.2⟩
    have hd₀ := vertexDenominator_pos hm le_rfl (lam := 0) ⟨Ioc_subset_Icc_self hu.1, hu.2⟩
    exact (continuousAt_const.mul ((h₀.div hQ' hd.ne').log (div_ne_zero hd₀.ne' hd.ne'))
      ).tendsto.mono_left nhdsWithin_le_nhds

/-- The regular rational part of the unrenormalised Dirac vertex integral, after extracting
its constant numerator at the soft corner. In square coordinates the Dirac numerator is
`-(2m²+Q²) + (2m²+Q²)s + (m²-Q²t(1-t))s²`. -/
def vertexDiracRegularIntegral (m Q2 lam : ℝ) : ℝ :=
  vertexRegularIntegral m Q2 lam fun u =>
    2 * m ^ 2 + Q2 + (m ^ 2 - Q2 * u.1 * (1 - u.1)) * u.2

lemma vertexDiracRegularIntegral_def (m Q2 lam : ℝ) : vertexDiracRegularIntegral m Q2 lam =
    vertexRegularIntegral m Q2 lam (fun u =>
      2 * m ^ 2 + Q2 + (m ^ 2 - Q2 * u.1 * (1 - u.1)) * u.2) := (rfl)

/-- The regular rational part of the Dirac vertex integral has a finite photon-mass limit. -/
theorem tendsto_vertexDiracRegularIntegral {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    Tendsto (vertexDiracRegularIntegral m Q2) (𝓝[>] 0) (𝓝 (vertexDiracRegularIntegral m Q2 0)) := by
  simp only [vertexDiracRegularIntegral_def]
  exact tendsto_vertexRegularIntegral hm hQ (by fun_prop)

/-- The Dirac vertex correction `F₁(-Q²)-1` at order `α`, with the zero-transfer subtraction
performed at the same photon mass. The scalar triangle contains the full soft singularity. -/
def vertexDiracCorrection (α m Q2 lam : ℝ) : ℝ :=
  α / (2 * Real.pi) * (-(2 * m ^ 2 + Q2) * vertexTriangleIntegral m Q2 lam +
    2 * m ^ 2 * vertexTriangleIntegral m 0 lam + vertexDiracRegularIntegral m Q2 lam -
    vertexDiracRegularIntegral m 0 lam + vertexLogIntegral m Q2 lam)

lemma vertexDiracCorrection_def (α m Q2 lam : ℝ) : vertexDiracCorrection α m Q2 lam =
    α / (2 * Real.pi) * (-(2 * m ^ 2 + Q2) * vertexTriangleIntegral m Q2 lam +
      2 * m ^ 2 * vertexTriangleIntegral m 0 lam + vertexDiracRegularIntegral m Q2 lam -
      vertexDiracRegularIntegral m 0 lam + vertexLogIntegral m Q2 lam) := (rfl)

@[simp] theorem vertexDiracCorrection_zero_transfer (α m lam : ℝ) :
    vertexDiracCorrection α m 0 lam = 0 := by
  rw [vertexDiracCorrection_def, vertexLogIntegral_zero_transfer]
  ring

/-- The numerator of the Dirac form factor in square Feynman coordinates, before the radial
Jacobian is included. Here `x = st`, `y = s(1-t)`, `z = 1-s`. -/
def vertexDiracNumerator (m Q2 : ℝ) (u : ℝ × ℝ) : ℝ :=
  m ^ 2 * (1 - 4 * (1 - u.2) + (1 - u.2) ^ 2) -
    Q2 * (1 - u.2 * u.1) * (1 - u.2 * (1 - u.1))

lemma vertexDiracNumerator_def (m Q2 : ℝ) (u : ℝ × ℝ) : vertexDiracNumerator m Q2 u =
    m ^ 2 * (1 - 4 * (1 - u.2) + (1 - u.2) ^ 2) -
      Q2 * (1 - u.2 * u.1) * (1 - u.2 * (1 - u.1)) := (rfl)

private lemma vertexDiracNumerator_eq_neg_add (m Q2 : ℝ) (u : ℝ × ℝ) :
    vertexDiracNumerator m Q2 u = -(2 * m ^ 2 + Q2) +
      u.2 * (2 * m ^ 2 + Q2 + (m ^ 2 - Q2 * u.1 * (1 - u.1)) * u.2) := by
  rw [vertexDiracNumerator_def]
  ring

/-- The separated Dirac correction agrees with the full on-shell-subtracted parameter
integral at nonzero photon mass. -/
theorem vertexDiracCorrection_eq_integral (α : ℝ) {m Q2 lam : ℝ} (hm : m ≠ 0)
    (hQ : 0 ≤ Q2) (hlam : lam ≠ 0) : vertexDiracCorrection α m Q2 lam =
    α / (2 * Real.pi) * ∫ u, u.2 *
      (Real.log (vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u) +
        vertexDiracNumerator m Q2 u / vertexDenominator m Q2 lam u -
        vertexDiracNumerator m 0 u / vertexDenominator m 0 lam u) ∂μsq := by
  let f (q : ℝ) (u : ℝ × ℝ) := u.2 / vertexDenominator m q lam u
  let g (q : ℝ) (u : ℝ × ℝ) := u.2 ^ 2 *
    (2 * m ^ 2 + q + (m ^ 2 - q * u.1 * (1 - u.1)) * u.2) / vertexDenominator m q lam u
  let L (u : ℝ × ℝ) := u.2 * Real.log (vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u)
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hcont (q : ℝ) : Continuous (vertexDenominator m q lam) :=
    (continuous_vertexDenominator m q).comp (continuous_const.prodMk continuous_id)
  have hne (q : ℝ) (hq : 0 ≤ q) (u : ℝ × ℝ) (hu : u ∈ K) :
      vertexDenominator m q lam u ≠ 0 :=
    (vertexDenominator_pos_of_regulator_ne_zero hm hq hlam hu).ne'
  -- All terms are integrable before the regulator is removed.
  have hI (p : ℝ × ℝ → ℝ) (hp : ContinuousOn p K) : Integrable p μsq := by
    rw [Measure.prod_restrict]
    exact (hp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hf (q : ℝ) (hq : 0 ≤ q) : Integrable (f q) μsq := by
    apply hI
    exact continuous_snd.continuousOn.div (hcont q).continuousOn (hne q hq)
  have hg (q : ℝ) (hq : 0 ≤ q) : Integrable (g q) μsq := by
    apply hI
    unfold g
    exact ContinuousOn.div (by fun_prop) (hcont q).continuousOn (hne q hq)
  have hL : Integrable L μsq := by
    apply hI
    unfold L
    exact continuous_snd.continuousOn.mul (((hcont 0).continuousOn.div (hcont Q2).continuousOn
      (hne Q2 hQ)).log fun u hu => div_ne_zero (hne 0 le_rfl u hu) (hne Q2 hQ u hu))
  have htri (q : ℝ) (hq : 0 ≤ q) : vertexTriangleIntegral m q lam = ∫ u, f q u ∂μsq :=
    vertexTriangleIntegral_eq_integral_prod hm hq hlam
  have hreg (q : ℝ) : vertexDiracRegularIntegral m q lam = ∫ u, g q u ∂μsq := by
    rw [vertexDiracRegularIntegral_def, vertexRegularIntegral_def]
  -- Combine the separated integrals, then recover the original polynomial numerator.
  rw [vertexDiracCorrection_def, htri Q2 hQ, htri 0 le_rfl, hreg Q2, hreg 0, vertexLogIntegral_def]
  congr 1
  calc
    _ = ∫ u, -(2 * m ^ 2 + Q2) * f Q2 u + 2 * m ^ 2 * f 0 u + g Q2 u - g 0 u + L u ∂μsq := by
      have h₁ := (hf Q2 hQ).const_mul (-(2 * m ^ 2 + Q2))
      have h₀ := (hf 0 le_rfl).const_mul (2 * m ^ 2)
      rw [MeasureTheory.integral_add (((h₁.fun_add h₀).fun_add (hg Q2 hQ)).sub' (hg 0 le_rfl)) hL,
        MeasureTheory.integral_sub ((h₁.fun_add h₀).fun_add (hg Q2 hQ)) (hg 0 le_rfl),
        MeasureTheory.integral_add (h₁.fun_add h₀) (hg Q2 hQ),
        MeasureTheory.integral_add h₁ h₀, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      exact Eventually.of_forall fun u => by
        simp only [f, g, L, vertexDiracNumerator_eq_neg_add, div_eq_mul_inv]
        ring

/-- Finite part of the renormalised Dirac correction after subtracting its logarithm in
 the mass units used for the photon regulator. -/
def vertexDiracFinitePart (α m Q2 : ℝ) : ℝ :=
  α / (2 * Real.pi) * (-(2 * m ^ 2 + Q2) * vertexTriangleFinitePart m Q2 +
    2 * m ^ 2 * vertexTriangleFinitePart m 0 + vertexDiracRegularIntegral m Q2 0 -
    vertexDiracRegularIntegral m 0 0 + vertexLogIntegral m Q2 0)

lemma vertexDiracFinitePart_def (α m Q2 : ℝ) : vertexDiracFinitePart α m Q2 =
    α / (2 * Real.pi) * (-(2 * m ^ 2 + Q2) * vertexTriangleFinitePart m Q2 +
      2 * m ^ 2 * vertexTriangleFinitePart m 0 + vertexDiracRegularIntegral m Q2 0 -
      vertexDiracRegularIntegral m 0 0 + vertexLogIntegral m Q2 0) := (rfl)

@[simp] theorem vertexDiracFinitePart_zero_transfer (α m : ℝ) :
    vertexDiracFinitePart α m 0 = 0 := by
  rw [vertexDiracFinitePart_def, vertexLogIntegral_zero_transfer]
  ring

/-- The logarithmic singularity of the one-loop Dirac correction has the opposite sign
 from soft-real emission and exactly the charged-line angular coefficient. -/
theorem tendsto_vertexDiracCorrection_add_log (α : ℝ) {m Q2 : ℝ} (hm : m ≠ 0)
    (hQ : 0 ≤ Q2) :
    Tendsto (fun lam => vertexDiracCorrection α m Q2 lam + α / (2 * Real.pi) *
      chargedLineAngularAverage (vertexRelativeSpeed m Q2) 1 * Real.log lam⁻¹)
      (𝓝[>] 0) (𝓝 (vertexDiracFinitePart α m Q2)) := by
  have h₁ := (tendsto_vertexTriangleIntegral_sub_log hm hQ).const_mul (-(2 * m ^ 2 + Q2))
  have h₀ := (tendsto_vertexTriangleIntegral_sub_log hm le_rfl).const_mul (2 * m ^ 2)
  have hlim := ((((h₁.add h₀).add (tendsto_vertexDiracRegularIntegral hm hQ)).sub
    (tendsto_vertexDiracRegularIntegral hm le_rfl)).add (tendsto_vertexLogIntegral hm hQ)).const_mul
    (α / (2 * Real.pi))
  rw [vertexDiracFinitePart_def]
  refine hlim.congr fun lam => ?_
  rw [vertexDiracCorrection_def,
    ← mul_vertexTriangleLogCoefficient_sub_two_eq_chargedLineAngularAverage hm hQ,
    vertexTriangleLogCoefficient_zero_transfer]
  field_simp [hm, Real.pi_ne_zero]; ring

/-- At positive coupling and strictly spacelike transfer the one-loop Dirac correction
really diverges to negative infinity as the photon mass is removed. -/
theorem tendsto_vertexDiracCorrection_nhdsGT_zero_atBot {α m Q2 : ℝ}
    (hα : 0 < α) (hm : m ≠ 0) (hQ : 0 < Q2) :
    Tendsto (vertexDiracCorrection α m Q2) (𝓝[>] 0) atBot := by
  have hβ := vertexRelativeSpeed_mem_Ioo hm hQ
  have hc := chargedLineAngularAverage_one_pos (abs_vertexRelativeSpeed_lt_one hm hQ.le) hβ.1.ne'
  have hlog := Real.tendsto_log_nhdsGT_zero.const_mul_atBot
    (mul_pos (div_pos hα (mul_pos two_pos Real.pi_pos)) hc)
  exact (hlog.atBot_add (tendsto_vertexDiracCorrection_add_log α hm hQ.le)).congr
    (fun lam => by simp only [Real.log_inv]; ring)

/-- The Pauli form factor `F₂(-Q²)` at order `α`. Its numerator, including the Jacobian,
is `2m² (1-s) s²`, so it belongs entirely to the regular triangle integrals. -/
def vertexPauliFormFactor (α m Q2 lam : ℝ) : ℝ :=
  α * m ^ 2 / Real.pi * vertexRegularIntegral m Q2 lam (fun u => 1 - u.2)

lemma vertexPauliFormFactor_def (α m Q2 lam : ℝ) : vertexPauliFormFactor α m Q2 lam =
    α * m ^ 2 / Real.pi * vertexRegularIntegral m Q2 lam (fun u => 1 - u.2) := (rfl)

/-- With the regulator removed the radial integral is elementary, leaving precisely the
 scalar triangle logarithm coefficient as the transfer-dependent part of the Pauli factor. -/
@[simp] theorem vertexPauliFormFactor_zero_regulator (α m Q2 : ℝ) :
    vertexPauliFormFactor α m Q2 0 =
      α * m ^ 2 / (2 * Real.pi) * vertexTriangleLogCoefficient m Q2 := by
  rw [vertexPauliFormFactor_def, vertexRegularIntegral_zero_regulator]
  have heq : (fun u : ℝ × ℝ => (1 - u.2) / vertexParameterMassSq m Q2 u.1) =
      fun u => (vertexParameterMassSq m Q2 u.1)⁻¹ * (1 - u.2) := by
    funext u
    ring
  rw [heq, integral_prod_mul (fun t => (vertexParameterMassSq m Q2 t)⁻¹) (fun s : ℝ => 1 - s),
    vertexTriangleLogCoefficient_def,
    intervalIntegral.integral_of_le zero_le_one]
  have hrad : (∫ s : ℝ, (1 - s) ∂(volume.restrict (Ioc 0 1))) = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (g := fun s : ℝ => s) intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hrad]
  ring

/-- The one-loop Pauli factor has a finite photon-mass limit for every spacelike transfer,
 expressed by the evaluated scalar coefficient. -/
theorem tendsto_vertexPauliFormFactor (α : ℝ) {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    Tendsto (vertexPauliFormFactor α m Q2) (𝓝[>] 0)
      (𝓝 (α * m ^ 2 / (2 * Real.pi) * vertexTriangleLogCoefficient m Q2)) := by
  rw [← vertexPauliFormFactor_zero_regulator α m Q2]
  unfold vertexPauliFormFactor
  simpa only using
    (tendsto_vertexRegularIntegral hm hQ (P := fun u => 1 - u.2) (by fun_prop)).const_mul
      (α * m ^ 2 / Real.pi)

/-- Schwinger's one-loop anomalous magnetic moment is the zero-transfer Pauli limit. -/
theorem tendsto_vertexPauliFormFactor_zero_transfer (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    Tendsto (vertexPauliFormFactor α m 0) (𝓝[>] 0) (𝓝 (α / (2 * Real.pi))) := by
  have h := tendsto_vertexPauliFormFactor α hm (Q2 := 0) le_rfl
  rw [vertexTriangleLogCoefficient_zero_transfer] at h
  have heq : α * m ^ 2 / (2 * Real.pi) * (m ^ 2)⁻¹ = α / (2 * Real.pi) := by
    field_simp [hm, Real.pi_ne_zero]
  rwa [heq] at h

/-- The Dirac part of the virtual relative correction (twice the amplitude correction)
 plus the soft-real relative correction of a unit-charged lepton line has a finite limit.
 The soft cutoff is measured in the incoming lepton rest frame, as in `SoftEmission`.
 The Pauli term is separately finite by `tendsto_vertexPauliFormFactor`. -/
theorem tendsto_two_mul_vertexDiracCorrection_add_chargedLineSoftRelativeCorrection
    (α : ℝ) {m Q2 ω₀ : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) (hω : 0 < ω₀) :
    let β := vertexRelativeSpeed m Q2
    Tendsto (fun lam => 2 * vertexDiracCorrection α m Q2 lam +
      chargedLineSoftRelativeCorrection α 1 β lam ω₀) (𝓝[>] 0)
      (𝓝 (2 * vertexDiracFinitePart α m Q2 + α / Real.pi *
        (chargedLineSoftRemainder β + chargedLineAngularAverage β 1 * Real.log ω₀))) := by
  dsimp only
  let β := vertexRelativeSpeed m Q2
  have hd := (tendsto_vertexDiracCorrection_add_log α hm hQ).const_mul 2
  have hs := tendsto_chargedLineSoftRelativeCorrection_sub_log α 1
    (abs_vertexRelativeSpeed_lt_one hm hQ) hω
  simp only [one_pow, mul_one] at hs
  have hlim := (hd.add hs).add_const (α / Real.pi * (chargedLineAngularAverage β 1 * Real.log ω₀))
  have heq : 2 * vertexDiracFinitePart α m Q2 + α / Real.pi * chargedLineSoftRemainder β +
      α / Real.pi * (chargedLineAngularAverage β 1 * Real.log ω₀) =
      2 * vertexDiracFinitePart α m Q2 + α / Real.pi *
        (chargedLineSoftRemainder β + chargedLineAngularAverage β 1 * Real.log ω₀) := by ring
  rw [← heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with lam hlam
  rw [Real.log_div hω.ne' (ne_of_gt hlam), Real.log_inv]
  dsimp only [β]
  ring

end EpsilonEridani.QFT.Scattering.DIS.Corrections
