/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The infrared logarithm of the on-shell vertex triangle

For a lepton of mass `m` and spacelike transfer `Q2 = -q²`, the scalar triangle with photon
mass `lam` has Feynman denominator `m²(x+y)² + Q2*x*y + lam²(1-x-y)` on the simplex
`x,y ≥ 0`, `x+y ≤ 1`. We use the square coordinates `s = x+y`, `t = x/(x+y)`;
the Jacobian is `s`. This is the scalar denominator in the on-shell QED vertex form factors
(see Peskin and Schroeder, *An Introduction to Quantum Field Theory*, §§6.3–6.4).

The radial integral in `s` separates a logarithm and a remainder tending to zero. This
isolates the infrared divergence at finite lepton mass, including its finite part, without
requiring the dilogarithmic evaluation of the full vertex. The triangle is stripped of the
loop normalization and numerator coefficients. The coefficient is evaluated using
`Real.hasDerivAt_artanh` from TauCeti, then compared to the angular average of
`SoftEmission` to prove cancellation in the singular triangle sector.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Set Filter MeasureTheory intervalIntegral Lorentz.Vector
open scoped Topology Lorentz.Vector

/-- The effective squared mass of the on-shell vertex triangle at fixed ratio of the two
fermion Feynman parameters. -/
def vertexParameterMassSq (m Q2 t : ℝ) : ℝ := m ^ 2 + Q2 * t * (1 - t)

lemma vertexParameterMassSq_def (m Q2 t : ℝ) :
    vertexParameterMassSq m Q2 t = m ^ 2 + Q2 * t * (1 - t) := (rfl)

@[simp] lemma vertexParameterMassSq_zero_transfer (m t : ℝ) :
    vertexParameterMassSq m 0 t = m ^ 2 := by simp [vertexParameterMassSq_def]

lemma sq_le_vertexParameterMassSq {m Q2 t : ℝ} (hQ : 0 ≤ Q2) (ht : t ∈ Icc 0 1) :
    m ^ 2 ≤ vertexParameterMassSq m Q2 t := by
  rw [vertexParameterMassSq_def]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hQ ht.1) (sub_nonneg.mpr ht.2))

/-- The reduced scalar vertex triangle in square Feynman-parameter coordinates, with a
photon mass regulator. The physical domain is `m ≠ 0`, `Q2 ≥ 0`, `lam > 0`. -/
def vertexTriangleIntegral (m Q2 lam : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
    s / (vertexParameterMassSq m Q2 t * s ^ 2 + lam ^ 2 * (1 - s))

lemma vertexTriangleIntegral_def (m Q2 lam : ℝ) : vertexTriangleIntegral m Q2 lam =
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      s / (vertexParameterMassSq m Q2 t * s ^ 2 + lam ^ 2 * (1 - s)) := (rfl)

/-- Coefficient of `log (1/lam)` in the scalar vertex triangle. -/
def vertexTriangleLogCoefficient (m Q2 : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (vertexParameterMassSq m Q2 t)⁻¹

lemma vertexTriangleLogCoefficient_def (m Q2 : ℝ) : vertexTriangleLogCoefficient m Q2 =
    ∫ t in (0 : ℝ)..1, (vertexParameterMassSq m Q2 t)⁻¹ := (rfl)

@[simp] lemma vertexTriangleLogCoefficient_zero_transfer (m : ℝ) :
    vertexTriangleLogCoefficient m 0 = (m ^ 2)⁻¹ := by
  simp [vertexTriangleLogCoefficient_def]

private lemma radialDenominator_pos {a lam s : ℝ} (ha : 0 < a) (hlam : lam ≠ 0)
    (hs : s ∈ Icc 0 1) : 0 < a * s ^ 2 + lam ^ 2 * (1 - s) := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, sq_pos_of_ne_zero hlam]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_pos h))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs.2))

private lemma radialIntegral_eq {a lam : ℝ} (ha : 0 < a) (hlam : lam ≠ 0) :
    (∫ s in (0 : ℝ)..1, s / (a * s ^ 2 + lam ^ 2 * (1 - s))) =
      Real.log (a / lam ^ 2) / (2 * a) +
        ∫ s in (0 : ℝ)..1, lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s))) := by
  let D : ℝ → ℝ := fun s => a * s ^ 2 + lam ^ 2 * (1 - s)
  have hD (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : 0 < D s :=
    radialDenominator_pos ha hlam (by simpa only [uIcc_of_le zero_le_one] using hs)
  have hDeriv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => Real.log (D s) / (2 * a))
        ((2 * a * s - lam ^ 2) / (2 * a * D s)) s := by
    have hd : HasDerivAt D (2 * a * s - lam ^ 2) s := by
      dsimp only [D]
      convert (((hasDerivAt_id s).pow 2).const_mul a).add
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (lam ^ 2)) using 1
      · rfl
      · simp
        ring
    convert (hd.log (hD s hs).ne').div_const (2 * a) using 1
    rw [div_div, mul_comm (D s)]
  have hJ : IntervalIntegrable (fun s => (2 * a * s - lam ^ 2) / (2 * a * D s))
      volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs =>
      mul_ne_zero (by positivity) (hD s hs).ne').intervalIntegrable
  have hR : IntervalIntegrable (fun s => lam ^ 2 / (2 * a * D s)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun s hs =>
      mul_ne_zero (by positivity) (hD s hs).ne').intervalIntegrable
  calc
    _ = ∫ s in (0 : ℝ)..1,
        ((2 * a * s - lam ^ 2) / (2 * a * D s) + lam ^ 2 / (2 * a * D s)) := by
      apply integral_congr
      intro s hs
      dsimp only [D]
      field_simp [ha.ne', (hD s hs).ne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hJ hR, integral_eq_sub_of_hasDerivAt hDeriv hJ]
      have hD₁ : D 1 = a := by simp [D]
      have hD₀ : D 0 = lam ^ 2 := by simp [D]
      rw [hD₁, hD₀, Real.log_div ha.ne' (pow_ne_zero _ hlam)]
      ring

private lemma radialRemainder_nonneg_le {a lam s : ℝ} (ha : 0 < a)
    (hlam : lam ≠ 0) (hsmall : lam ^ 2 ≤ a) (hs : s ∈ Ioc 0 1) :
    0 ≤ lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s))) ∧
      lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s))) ≤ 2 / a := by
  have hd := radialDenominator_pos ha hlam (Ioc_subset_Icc_self hs)
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) ha).2 ?_⟩
  suffices lam ^ 2 ≤ 4 * (a * s ^ 2 + lam ^ 2 * (1 - s)) by
    nlinarith [mul_le_mul_of_nonneg_right this ha.le]
  by_cases h : s ≤ 1 / 2
  · nlinarith [mul_nonneg ha.le (sq_nonneg s), mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr h)]
  · have hs' : 1 / 4 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    nlinarith [mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hs' ha.le]

private lemma tendsto_radialRemainder {a : ℝ} (ha : 0 < a) :
    Tendsto (fun lam : ℝ => ∫ s in (0 : ℝ)..1,
      lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s)))) (𝓝[>] 0) (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hsmall : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam ^ 2 ≤ a := by
    exact (continuousAt_id.pow 2).continuousWithinAt.eventually_le_const (by simpa using ha)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (l := 𝓝[>] (0 : ℝ))
    (F := fun lam s => lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s))))
    (f := fun _ => (0 : ℝ)) (fun _ => 2 / a)
    (Eventually.of_forall fun _ => (Measurable.div (by fun_prop)
      (by fun_prop)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [hsmall, self_mem_nhdsWithin] with lam hl hlam
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨h₁, h₂⟩ := radialRemainder_nonneg_le ha (ne_of_gt hlam) hl hs
    rwa [Real.norm_of_nonneg h₁]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hc : ContinuousAt (fun lam : ℝ =>
        lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s)))) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp [ha.ne', hs.1.ne']
    convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) using 1
    simp

/-- The finite part of the scalar triangle in the photon-mass scheme after subtracting the
logarithm in the same mass units as `lam`. -/
def vertexTriangleFinitePart (m Q2 : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log (vertexParameterMassSq m Q2 t) /
    (2 * vertexParameterMassSq m Q2 t)

lemma vertexTriangleFinitePart_def (m Q2 : ℝ) : vertexTriangleFinitePart m Q2 =
    ∫ t in (0 : ℝ)..1, Real.log (vertexParameterMassSq m Q2 t) /
      (2 * vertexParameterMassSq m Q2 t) := (rfl)

@[simp] lemma vertexTriangleFinitePart_zero_transfer (m : ℝ) :
    vertexTriangleFinitePart m 0 = Real.log (m ^ 2) / (2 * m ^ 2) := by
  simp [vertexTriangleFinitePart_def]

/-- At fixed nonzero lepton mass and spacelike transfer the scalar triangle has exactly a
logarithmic infrared singularity, with a finite remainder given by a one-dimensional integral. -/
theorem tendsto_vertexTriangleIntegral_sub_log {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    Tendsto (fun lam => vertexTriangleIntegral m Q2 lam -
      Real.log lam⁻¹ * vertexTriangleLogCoefficient m Q2) (𝓝[>] 0)
      (𝓝 (vertexTriangleFinitePart m Q2)) := by
  let A := vertexParameterMassSq m Q2
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hA (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < A t :=
    hm2.trans_le (sq_le_vertexParameterMassSq hQ ht)
  have hcont : Continuous A := by
    unfold A vertexParameterMassSq
    fun_prop
  -- The residual radial integral has a uniform bound because A(t) ≥ m².
  let R (lam t : ℝ) := ∫ s in (0 : ℝ)..1,
    lam ^ 2 / (2 * A t * (A t * s ^ 2 + lam ^ 2 * (1 - s)))
  have hmeas (lam : ℝ) : StronglyMeasurable (R lam) := by
    simp only [R, intervalIntegral.integral_of_le zero_le_one]
    apply StronglyMeasurable.integral_prod_right
    exact (Measurable.div (by fun_prop) (by fun_prop)).stronglyMeasurable
  have hbound {lam : ℝ} (hlam : 0 < lam) (hsmall : lam ^ 2 ≤ m ^ 2)
      {t : ℝ} (ht : t ∈ Ioc 0 1) : ‖R lam t‖ ≤ 2 / m ^ 2 := by
    have ht' := Ioc_subset_Icc_self ht
    have hle := sq_le_vertexParameterMassSq (m := m) hQ ht'
    calc
      _ ≤ 2 / A t := by
        simpa only [R, sub_zero, abs_one, mul_one] using
          (norm_integral_le_of_norm_le_const (a := 0) (b := 1)
            (C := 2 / A t)
            (f := fun s => lam ^ 2 /
              (2 * A t * (A t * s ^ 2 + lam ^ 2 * (1 - s)))) fun s hs => by
            rw [uIoc_of_le zero_le_one] at hs
            obtain ⟨h₁, h₂⟩ := radialRemainder_nonneg_le (hA t ht') hlam.ne'
              (hsmall.trans hle) hs
            rwa [Real.norm_of_nonneg h₁])
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hm2 hle
  have hsmall : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam ^ 2 ≤ m ^ 2 :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually_le_const (by simpa using hm2)
  -- Dominated convergence in the remaining parameter removes this residual integral.
  have hR : Tendsto (fun lam => ∫ t in (0 : ℝ)..1, R lam t) (𝓝[>] 0) (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (l := 𝓝[>] (0 : ℝ)) (F := R)
      (f := fun _ => (0 : ℝ))
      (fun _ => 2 / m ^ 2) (Eventually.of_forall fun lam => (hmeas lam).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [hsmall, self_mem_nhdsWithin] with lam hl hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hbound hlam hl ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact tendsto_radialRemainder (hA t (Ioc_subset_Icc_self ht))
  -- Reassemble the logarithm and finite part using the radial antiderivative.
  have hlog : IntervalIntegrable (fun t => Real.log (A t) / (2 * A t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (hcont.continuousOn.log fun t ht => (hA t ht).ne').div (by fun_prop)
      fun t ht => mul_ne_zero (by norm_num) (hA t ht).ne'
  have hinv : IntervalIntegrable (fun t => (A t)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact hcont.continuousOn.inv₀ fun t ht => (hA t ht).ne'
  have hlim := hR.const_add (vertexTriangleFinitePart m Q2)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  · filter_upwards [hsmall, self_mem_nhdsWithin] with lam hl hlam
    have hRi : IntervalIntegrable (R lam) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      apply (integrable_const (2 / m ^ 2) : Integrable _ (volume.restrict (Ioc (0 : ℝ) 1))).mono'
        (hmeas lam).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hbound hlam hl ht
    rw [vertexTriangleIntegral_def, vertexTriangleLogCoefficient_def, vertexTriangleFinitePart_def]
    have hEq : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        s / (A t * s ^ 2 + lam ^ 2 * (1 - s))) =
        ∫ t in (0 : ℝ)..1,
          (Real.log (A t) / (2 * A t) + Real.log lam⁻¹ * (A t)⁻¹) + R lam t := by
      apply integral_congr
      intro t ht
      have ht' : t ∈ Icc 0 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      dsimp only
      rw [radialIntegral_eq (hA t ht') hlam.ne',
        Real.log_div (hA t ht').ne' (pow_ne_zero _ hlam.ne'),
        Real.log_pow, Real.log_inv]
      dsimp only [R]
      ring
    rw [hEq, intervalIntegral.integral_add (hlog.add (hinv.const_mul _)) hRi,
      intervalIntegral.integral_add hlog (hinv.const_mul _), intervalIntegral.integral_const_mul]
    ring

/-- The triangle logarithm coefficient in terms of the half-rapidity parameter `ρ`, whose
square is `Q2 / (4*m² + Q2)`. -/
theorem vertexTriangleLogCoefficient_eq_log {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 < Q2) :
    let ρ := Real.sqrt (Q2 / (4 * m ^ 2 + Q2))
    vertexTriangleLogCoefficient m Q2 =
      2 * Real.log ((1 + ρ) / (1 - ρ)) / ((4 * m ^ 2 + Q2) * ρ) := by
  dsimp only
  set ρ := Real.sqrt (Q2 / (4 * m ^ 2 + Q2))
  have hmass : 0 < 4 * m ^ 2 + Q2 := by positivity
  have hsq : ρ ^ 2 = Q2 / (4 * m ^ 2 + Q2) := Real.sq_sqrt (by positivity)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (div_pos hQ hmass)
  have hρ₁ : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by
    rw [one_pow, div_lt_one hmass]
    nlinarith [sq_pos_of_ne_zero hm])
  let a := m ^ 2 + Q2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : ∀ t : ℝ, vertexParameterMassSq m Q2 t = a * (1 - (ρ * (2 * t - 1)) ^ 2) := by
    intro t
    have hh := (eq_div_iff (by positivity : 4 * m ^ 2 + Q2 ≠ 0)).mp hsq
    rw [vertexParameterMassSq_def]
    dsimp only [a]
    linear_combination (2 * t - 1) ^ 2 / 4 * hh
  let f (t : ℝ) := Real.artanh (ρ * (2 * t - 1)) / (2 * a * ρ)
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt f (vertexParameterMassSq m Q2 t)⁻¹ t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hlt : |ρ * (2 * t - 1)| < 1 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1],
          by linarith [ht.2]⟩) hρ.le
        _ < 1 := by simpa using hρ₁
    have hlin : HasDerivAt (fun t : ℝ => ρ * (2 * t - 1)) (2 * ρ) t := by
      convert ((((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul ρ) using 1
      · rfl
      · ring
    convert ((Real.hasDerivAt_artanh (abs_lt.mp hlt)).comp t hlin).div_const (2 * a * ρ) using 1
    · rfl
    · rw [heq, mul_inv, div_eq_mul_inv]
      field_simp [ha.ne', hρ.ne']
  have hi : IntervalIntegrable (fun t => (vertexParameterMassSq m Q2 t)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine ContinuousOn.inv₀ (by unfold vertexParameterMassSq; fun_prop) fun t ht => ?_
    exact (lt_of_lt_of_le (sq_pos_of_ne_zero hm) (sq_le_vertexParameterMassSq hQ.le ht)).ne'
  rw [vertexTriangleLogCoefficient_def, integral_eq_sub_of_hasDerivAt hd hi]
  have hf1 : f 1 = Real.artanh ρ / (2 * a * ρ) := by norm_num [f]
  have hf0 : f 0 = -Real.artanh ρ / (2 * a * ρ) := by simp [f]
  have hden : 4 * m ^ 2 + Q2 = 4 * a := by dsimp [a]; ring
  rw [hf1, hf0, Real.artanh_eq_half_log ⟨by linarith, hρ₁.le⟩, hden]
  ring_nf

/-- The soft-real logarithm coefficient equals the difference of the virtual triangle
coefficients at transfer `Q2` and zero transfer, weighted by the soft-limit Dirac numerators
`2 p·p' = 2m² + Q2` and `2m²`. The speed is the invariant relative speed for the two
on-shell momenta. -/
theorem vertexTriangleLogCoefficient_sub_zero_eq_angularAverage {m Q2 : ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    let β := Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2)
    (2 * m ^ 2 + Q2) * vertexTriangleLogCoefficient m Q2 - 2 =
      chargedLineAngularAverage β 1 := by
  dsimp only
  rcases hQ.eq_or_lt with h | h
  · subst Q2
    simp [hm, vertexTriangleLogCoefficient_zero_transfer]
  set ρ := Real.sqrt (Q2 / (4 * m ^ 2 + Q2)) with hρdef
  have hd : 0 < 4 * m ^ 2 + Q2 := by positivity
  have hp : 0 < m ^ 2 + Q2 / 2 := by positivity
  have hρsq : ρ ^ 2 = Q2 / (4 * m ^ 2 + Q2) := Real.sq_sqrt (by positivity)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (div_pos h hd)
  have hρ₁ : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by
    rw [one_pow, div_lt_one hd]
    nlinarith [sq_pos_of_ne_zero hm])
  let β := 2 * ρ / (1 + ρ ^ 2)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ₁ : β < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hρ₁.ne)]
  have hβeq : Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2) = β := by
    apply (Real.sqrt_eq_iff_eq_sq ?_ hβ.le).mpr
    · dsimp only [β]
      rw [div_pow, mul_pow, hρsq]
      field_simp [hd.ne', hp.ne']
      ring
    · rw [sub_nonneg, div_le_one (sq_pos_of_pos hp)]
      nlinarith [mul_nonneg (sq_nonneg m) h.le, sq_nonneg Q2]
  have hratio : (1 + β) / (1 - β) = ((1 + ρ) / (1 - ρ)) ^ 2 := by
    have hplus : 1 + β = (1 + ρ) ^ 2 / (1 + ρ ^ 2) := by
      dsimp only [β]
      field_simp
      ring
    have hminus : 1 - β = (1 - ρ) ^ 2 / (1 + ρ ^ 2) := by
      dsimp only [β]
      field_simp
      ring
    rw [hplus, hminus, div_div_div_cancel_right₀ (by positivity), div_pow]
  rw [hβeq, chargedLineAngularAverage_one (by rwa [abs_of_pos hβ]) hβ.ne',
    hratio, Real.log_pow, vertexTriangleLogCoefficient_eq_log hm h]
  rw [← hρdef]
  dsimp only [β]
  have hsum : (1 + ρ ^ 2) * (4 * m ^ 2 + Q2) = 2 * (2 * m ^ 2 + Q2) := by
    rw [hρsq]
    field_simp [hd.ne']
    ring
  field_simp [hρ.ne', hd.ne', (by positivity : 1 + ρ ^ 2 ≠ 0)]
  nlinarith [congrArg (fun x => x * Real.log ((1 + ρ) / (1 - ρ))) hsum]

/-- For two on-shell lepton momenta the weighted virtual triangle logarithm is the
invariant null coefficient of the charged-line eikonal current. -/
theorem vertexTriangleLogCoefficient_sub_zero_eq_nullCoefficient {m : ℝ}
    {p p' : Lorentz.Vector 3} (hm : m ≠ 0) (hp : ⟪p, p⟫ₘ = m ^ 2)
    (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hQ : 0 ≤ -⟪p - p', p - p'⟫ₘ) :
    2 * ⟪p, p'⟫ₘ * vertexTriangleLogCoefficient m (-⟪p - p', p - p'⟫ₘ) - 2 =
      chargedLineNullCoefficient p p' := by
  have htransfer : ⟪p, p'⟫ₘ = m ^ 2 + (-⟪p - p', p - p'⟫ₘ) / 2 := by
    rw [minkowskiProduct_sub_self, hp, hp']
    ring
  have hn : 2 * ⟪p, p'⟫ₘ = 2 * m ^ 2 + (-⟪p - p', p - p'⟫ₘ) := by linarith
  rw [hn, chargedLineNullCoefficient_def, invariantRelativeSpeed_def, hp, hp', htransfer, ← sq]
  exact vertexTriangleLogCoefficient_sub_zero_eq_angularAverage hm hQ

/-- The infrared-singular triangle sector of the first-order relative cross-section correction
from the on-shell-renormalized Dirac form factor. The triangle coefficient is the numerator
at the soft corner of parameter space, with the corresponding zero-transfer subtraction.
The remaining terms of the vertex involve the numerator difference away from the soft corner
and logarithmic scalar integrals, whose limits require separate analysis.
`Q` is the charge in units of the positron charge. -/
def chargedLineVirtualTriangleCorrection (α Q m Q2 lam : ℝ) : ℝ :=
  α * Q ^ 2 / Real.pi * (2 * m ^ 2 * vertexTriangleIntegral m 0 lam -
    (2 * m ^ 2 + Q2) * vertexTriangleIntegral m Q2 lam)

lemma chargedLineVirtualTriangleCorrection_def (α Q m Q2 lam : ℝ) :
    chargedLineVirtualTriangleCorrection α Q m Q2 lam =
      α * Q ^ 2 / Real.pi * (2 * m ^ 2 * vertexTriangleIntegral m 0 lam -
        (2 * m ^ 2 + Q2) * vertexTriangleIntegral m Q2 lam) := (rfl)

@[simp] lemma chargedLineVirtualTriangleCorrection_zero_transfer (α Q m lam : ℝ) :
    chargedLineVirtualTriangleCorrection α Q m 0 lam = 0 := by
  simp [chargedLineVirtualTriangleCorrection_def]

/-- Subtracting the virtual triangle sector's infrared logarithm leaves a finite limit.
The coefficient of `log lam` in the relative cross-section correction is the same normalized
angular average as in the real soft correction, which multiplies `log (ω₀ / lam)`. -/
theorem tendsto_chargedLineVirtualTriangleCorrection_sub_log (α Q : ℝ) {m Q2 : ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    let β := Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2)
    Tendsto (fun lam => chargedLineVirtualTriangleCorrection α Q m Q2 lam -
      α * Q ^ 2 / Real.pi * (chargedLineAngularAverage β 1 * Real.log lam)) (𝓝[>] 0)
      (𝓝 (α * Q ^ 2 / Real.pi * (2 * m ^ 2 * vertexTriangleFinitePart m 0 -
        (2 * m ^ 2 + Q2) * vertexTriangleFinitePart m Q2))) := by
  dsimp only
  let β := Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2)
  have hcoef : (2 * m ^ 2 + Q2) * vertexTriangleLogCoefficient m Q2 - 2 =
      chargedLineAngularAverage β 1 := vertexTriangleLogCoefficient_sub_zero_eq_angularAverage hm hQ
  have hzero : 2 * m ^ 2 * vertexTriangleLogCoefficient m 0 = 2 := by
    rw [vertexTriangleLogCoefficient_zero_transfer, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm),
      mul_one]
  have hv := ((tendsto_vertexTriangleIntegral_sub_log hm (le_refl 0)).const_mul (2 * m ^ 2)).sub
    ((tendsto_vertexTriangleIntegral_sub_log hm hQ).const_mul (2 * m ^ 2 + Q2))
  refine (hv.const_mul (α * Q ^ 2 / Real.pi)).congr (fun lam => ?_)
  simp only [chargedLineVirtualTriangleCorrection_def, Real.log_inv]
  have he := congrArg (fun x => Real.log lam * x) hcoef
  have he₀ := congrArg (fun x => Real.log lam * x) hzero
  linear_combination α * Q ^ 2 / Real.pi * (he₀ - he)

/-- The virtual triangle sector and the massive-photon soft-real relative correction have a
finite joint limit at fixed nonzero lepton mass, fixed spacelike transfer and positive cutoff.
The soft logarithms cancel with exactly the same coefficient. -/
theorem tendsto_chargedLineVirtualTriangleCorrection_add_soft (α Q : ℝ) {m Q2 ω₀ : ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) (hω : 0 < ω₀) :
    let β := Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2)
    Tendsto (fun lam => chargedLineVirtualTriangleCorrection α Q m Q2 lam +
      chargedLineSoftRelativeCorrection α Q β lam ω₀) (𝓝[>] 0)
      (𝓝 (α * Q ^ 2 / Real.pi * (2 * m ^ 2 * vertexTriangleFinitePart m 0 -
        (2 * m ^ 2 + Q2) * vertexTriangleFinitePart m Q2 +
        chargedLineAngularAverage β 1 * Real.log ω₀ + chargedLineSoftRemainder β))) := by
  dsimp only
  set β := Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2) with hβdef
  have hβ : |β| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' zero_lt_one, one_pow]
    exact sub_lt_self _ (div_pos (sq_pos_of_pos (sq_pos_of_ne_zero hm)) (by positivity))
  have hv := tendsto_chargedLineVirtualTriangleCorrection_sub_log α Q hm hQ
  dsimp only at hv
  rw [← hβdef] at hv
  have hs := (tendsto_chargedLineSoftRelativeCorrection_sub_log α Q hβ hω).const_add
    (α * Q ^ 2 / Real.pi * (chargedLineAngularAverage β 1 * Real.log ω₀))
  have hlim := hv.add hs
  convert hlim.congr' ?_ using 1
  · ring_nf
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hl : 0 < lam := hlam
    rw [Real.log_div hω.ne' hl.ne']
    ring

end EpsilonEridani.QFT.Scattering.DIS.Corrections
