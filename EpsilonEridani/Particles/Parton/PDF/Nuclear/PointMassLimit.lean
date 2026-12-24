/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Convolution
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio

/-!
# The point-mass limit of the nucleon convolution

In the nucleon convolution model (`NuclearPdf.ConvolutionRepresentation`) the nuclear density at
per-nucleon momentum fraction `x ∈ (0, 1)` is
`f^A(x) = ∫_x^A φ_A(y) f^N(x / y) dy / y`,
an average of `f^N(x / y) / y` over the light-cone momentum fraction `y` of the struck nucleon,
with `φ_A` a probability density on `(0, A]`. Nucleons without Fermi motion or binding would all
carry `y = 1`, so that `φ_A` is the point mass at `y = 1` and `f^A = f^N`. That point mass is not
a function density and lies outside `NucleonMomentumDistribution`; this file proves the
corresponding limit statement instead.

Let `φ_n` be nucleon momentum distributions that concentrate at `y = 1`: for every `δ > 0`, the
probability `∫_{|y - 1| ≥ δ} φ_n` tends to zero. This is the usual characterisation of weak
convergence of probability measures to the point mass at `y = 1`. Such families exist for every
nucleus (`NucleonMomentumDistribution.exists_tendsto_integral_density`). If the free density
`f^N` is continuous on `(0, 1)` and bounded on `[x / A, 1)`, the range of `x / y` for
`y ∈ (x, A]`, then the convolution at `x` tends to `f^N(x)`
(`NucleonMomentumDistribution.tendsto_convolve_perNucleon`), and wherever `f^N(x) ≠ 0` the
modification ratio of the convolution tends to one
(`NucleonMomentumDistribution.tendsto_modificationRatio_convolve`).

The convergence is pointwise on `(0, 1)`. Neither the momentum normalisation
`NucleonMomentumDistribution.NucleonsCarryAllMomentum` nor any sum rule enters: the limit is a
property of the averaging alone. With bound nucleons identical to free ones, the departure of the
modification ratio from one at a fixed `x < 1` therefore vanishes as `φ_A` concentrates at
`y = 1`. At `x → 1⁻` the opposite happens for a fixed `φ_A` with weight above `y = 1`: the ratio
diverges (`EpsilonEridani.Particles.Parton.PDF.Nuclear.FermiRise`).

## Main results

* `NucleonMomentumDistribution.exists_tendsto_integral_density`: nucleon momentum distributions
  concentrating at `y = 1` exist for every nucleus.
* `NucleonMomentumDistribution.tendsto_convolve_perNucleon`: as the nucleon momentum
  distributions concentrate at `y = 1`, the convolution at `x ∈ (0, 1)` tends to `f^N(x)`.
* `NucleonMomentumDistribution.tendsto_modificationRatio_convolve`: the modification ratio of the
  convolution tends to one wherever `f^N(x) ≠ 0`.

## References

* L. L. Frankfurt and M. I. Strikman, *Hard nuclear processes and microscopic nuclear structure*,
  Phys. Rept. **160** (1988) 235.
* D. F. Geesaman, K. Saito and A. W. Thomas, *The nuclear EMC effect*,
  Ann. Rev. Nucl. Part. Sci. **45** (1995) 337.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Nuclei MeasureTheory Set Filter Topology

namespace NucleonMomentumDistribution

variable {nuc : Nucleus} {Flavor : Type}

/-- Multiplying by `φ_A` turns a cut-off at `y ≤ x` into a restriction to `(x, A]`, since `φ_A`
vanishes beyond `A`. -/
private lemma density_mul_indicator_Ioi (φ : NucleonMomentumDistribution nuc) (g : ℝ → ℝ)
    (x y : ℝ) : φ.density y * (Ioi x).indicator g y =
      (Ioc x nuc.massNumber).indicator (fun y => φ.density y * g y) y := by
  by_cases hy : y ∈ Ioc x nuc.massNumber
  · rw [indicator_of_mem hy, indicator_of_mem (mem_Ioi.2 hy.1)]
  · rw [indicator_of_notMem hy]
    by_cases hyx : y ∈ Ioi x
    · rw [φ.density_eq_zero_of_notMem y fun h => hy ⟨hyx, h.2⟩, zero_mul]
    · rw [indicator_of_notMem hyx, mul_zero]

/-- The nucleon convolution at `x ∈ (0, A]` as an integral over the whole real line of `φ_A`
against `y ↦ f^N(x / y) / y`, cut off at `y ≤ x`. -/
private lemma convolve_perNucleon_eq_integral_indicator (φ : NucleonMomentumDistribution nuc)
    (fN : Pdf Flavor) (i : Flavor) {x : ℝ} (Q2 : ℝ) (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) :
    (φ.convolve fN).perNucleon i x Q2 =
      ∫ y, φ.density y * (Ioi x).indicator (fun y => fN i (x / y) Q2 / y) y := by
  simp_rw [φ.convolve_perNucleon_eq_integral fN i Q2 hx, intervalIntegral.integral_of_le hx.2,
    density_mul_indicator_Ioi, integral_indicator measurableSet_Ioc, mul_div_assoc]

/-- The uniform nucleon momentum distribution on `(1 - ε, 1]`, for `0 < ε ≤ 1`. -/
private def uniformBelowOne (nuc : Nucleus) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    NucleonMomentumDistribution nuc where
  density := (Ioc (1 - ε) 1).indicator fun _ => ε⁻¹
  density_nonneg y := indicator_nonneg (fun _ _ => (inv_pos.2 hε.1).le) y
  density_eq_zero_of_notMem y hy := indicator_of_notMem (fun (h : y ∈ Ioc (1 - ε) 1) => hy
    ⟨(sub_nonneg.2 hε.2).trans_lt h.1, h.2.trans nuc.one_le_cast_massNumber⟩) _
  integral_density := by
    rw [intervalIntegral.integral_of_le nuc.cast_massNumber_pos.le,
      setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Ioc_inter_Ioc, max_eq_right (sub_nonneg.2 hε.2), min_eq_right nuc.one_le_cast_massNumber,
      measureReal_def, Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal hε.1.le,
      mul_inv_cancel₀ hε.1.ne']

/-- Nucleon momentum distributions concentrating at `y = 1` exist for every nucleus, so the
hypothesis of `tendsto_convolve_perNucleon` is satisfiable: the uniform distributions on
`(1 - 1 / (n + 1), 1]` put no probability at distance `δ` or more from `y = 1` once
`1 / (n + 1) < δ`. -/
theorem exists_tendsto_integral_density (nuc : Nucleus) :
    ∃ φ : ℕ → NucleonMomentumDistribution nuc,
      ∀ δ > 0, Tendsto (fun n => ∫ y in {y | δ ≤ |y - 1|}, (φ n).density y) atTop (𝓝 0) := by
  have hε (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (by simp) (by positivity)⟩
  refine ⟨fun n => uniformBelowOne nuc (hε n), fun δ hδ => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hδ)] with n hn
  refine (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_).symm
  -- The density of `uniformBelowOne` is, by definition, the indicator of `(1 - 1 / (n + 1), 1]`.
  refine indicator_of_notMem (fun hmem : y ∈ Ioc (1 - 1 / ((n : ℝ) + 1)) 1 => ?_)
    fun _ => (1 / ((n : ℝ) + 1))⁻¹
  rw [mem_ofPred_eq, abs_of_nonpos (sub_nonpos.2 hmem.2)] at hy
  linarith [hmem.1]

/-- The approximate-identity estimate for a nucleon momentum distribution: if `|G - c| ≤ ε` on the
part of the nuclear support within `δ` of `y = 1`, and `|G - c| ≤ B` on all of it, then `∫ φ_A G`
lies within `ε + B ∫_{|y - 1| ≥ δ} φ_A` of `c`. -/
private lemma abs_integral_density_mul_sub_le (φ : NucleonMomentumDistribution nuc) {G : ℝ → ℝ}
    (hG : Integrable fun y => φ.density y * G y) {c ε δ B : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ y ∈ Ioc (0 : ℝ) nuc.massNumber, |y - 1| < δ → |G y - c| ≤ ε)
    (hB : ∀ y ∈ Ioc (0 : ℝ) nuc.massNumber, |G y - c| ≤ B) :
    |(∫ y, φ.density y * G y) - c| ≤ ε + B * ∫ y in {y | δ ≤ |y - 1|}, φ.density y := by
  set S : Set ℝ := {y | δ ≤ |y - 1|} with hS_def
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hφ := φ.integrable_density
  -- The pointwise bound `φ_A |G - c| ≤ ε φ_A + B 1_S φ_A`, trivial off the nuclear support.
  have hpt : ∀ y, ‖φ.density y * G y - c * φ.density y‖ ≤
      ε * φ.density y + B * S.indicator φ.density y := by
    intro y
    by_cases hy : y ∈ Ioc (0 : ℝ) nuc.massNumber
    · have hφ0 := φ.density_nonneg y
      rw [Real.norm_eq_abs, mul_comm c, ← mul_sub, abs_mul, abs_of_nonneg hφ0]
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        nlinarith [hB y hy]
      · rw [indicator_of_notMem hyS, mul_zero, add_zero, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hε y hy (by simpa [hS_def] using hyS)) hφ0
    · simp [φ.density_eq_zero_of_notMem y hy, indicator_apply]
  have hbd : Integrable fun y => ε * φ.density y + B * S.indicator φ.density y :=
    (hφ.const_mul ε).add ((hφ.indicator hSm).const_mul B)
  have hest := norm_integral_le_of_norm_le hbd (Eventually.of_forall hpt)
  rwa [integral_sub hG (hφ.const_mul c), integral_const_mul, φ.integral_density_eq_one, mul_one,
    integral_add (hφ.const_mul _) ((hφ.indicator hSm).const_mul _), integral_const_mul,
    integral_const_mul, φ.integral_density_eq_one, mul_one, integral_indicator hSm,
    Real.norm_eq_abs] at hest

/-- **The point-mass limit of the nucleon convolution.** Let `φ_n` be nucleon momentum
distributions concentrating at `y = 1`, in the sense that the probability `∫_{|y - 1| ≥ δ} φ_n`
tends to zero for every `δ > 0`. If the free density `f^N` is continuous on `(0, 1)` and bounded
on `[x / A, 1)`, then at every `x ∈ (0, 1)` the convolution `∫_x^A φ_n(y) f^N(x / y) dy / y`
tends to `f^N(x)`. -/
theorem tendsto_convolve_perNucleon {ι : Type*} {l : Filter ι}
    {φ : ι → NucleonMomentumDistribution nuc}
    (hφ : ∀ δ > 0, Tendsto (fun n => ∫ y in {y | δ ≤ |y - 1|}, (φ n).density y) l (𝓝 0))
    (fN : Pdf Flavor) (i : Flavor) {x : ℝ} (Q2 : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn (fN i · Q2) (Ioo 0 1)) {C : ℝ}
    (hC : ∀ z ∈ Ico (x / nuc.massNumber) 1, |fN i z Q2| ≤ C) :
    Tendsto (fun n => ((φ n).convolve fN).perNucleon i x Q2) l (𝓝 (fN i x Q2)) := by
  have hA : (1 : ℝ) ≤ nuc.massNumber := nuc.one_le_cast_massNumber
  have hxA : x ∈ Ioc (0 : ℝ) nuc.massNumber := ⟨hx.1, hx.2.le.trans hA⟩
  -- The convolution at `x` is `∫ φ_n G` for the cut-off integrand `G` below.
  set G : ℝ → ℝ := (Ioi x).indicator fun y => fN i (x / y) Q2 / y with hG_def
  -- `G` is bounded by `C / x` on the nuclear support, and so is its value `f^N(x)` at `y = 1`.
  have hCx : |fN i x Q2| ≤ C := hC x ⟨div_le_self hx.1.le hA, hx.2⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hCx
  have hcM : |fN i x Q2| ≤ C / x :=
    hCx.trans ((le_div_iff₀ hx.1).2 (mul_le_of_le_one_right hC0 hx.2.le))
  have hGM : ∀ y ∈ Ioc (0 : ℝ) nuc.massNumber, |G y| ≤ C / x := by
    intro y hy
    by_cases hyx : x < y
    · have hy0 : 0 < y := hx.1.trans hyx
      rw [hG_def, indicator_of_mem (mem_Ioi.2 hyx), abs_div, abs_of_pos hy0]
      exact div_le_div₀ hC0
        (hC _ ⟨div_le_div_of_nonneg_left hx.1.le hy0 hy.2, (div_lt_one hy0).2 hyx⟩) hx.1 hyx.le
    · rw [hG_def, indicator_of_notMem hyx, abs_zero]
      exact div_nonneg hC0 hx.1.le
  -- `G` is continuous at `y = 1`, with value `f^N(x)` there.
  have hG1 : G 1 = fN i x Q2 := by
    rw [hG_def, indicator_of_mem (mem_Ioi.2 hx.2), div_one, div_one]
  have hGcont : ContinuousAt G 1 := by
    have hg : ContinuousAt (fun y => fN i (x / y) Q2 / y) 1 :=
      ((hc.continuousAt (Ioo_mem_nhds hx.1 hx.2)).comp_of_eq
        (continuousAt_const.div continuousAt_id one_ne_zero) (div_one x)).div
        continuousAt_id one_ne_zero
    exact hg.congr
      (by filter_upwards [Ioi_mem_nhds hx.2] with y hy using (indicator_of_mem hy _).symm)
  have hint (n : ι) : Integrable fun y => (φ n).density y * G y := by
    have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxA.2).1
      ((φ n).intervalIntegrable_convolve_integrand fN i Q2 hxA hc hC)).integrable_indicator
      measurableSet_Ioc
    simp only [mul_div_assoc] at h
    exact h.congr (Eventually.of_forall fun y => (density_mul_indicator_Ioi (φ n) _ x y).symm)
  -- Given `ε`, take `δ` from continuity of `G` at `1`; the mass of `φ_n` outside `(1 - δ, 1 + δ)`
  -- eventually contributes less than `ε / 2`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 hGcont (ε / 2) (half_pos hε)
  have hmass := (hφ δ hδ).const_mul (2 * (C / x))
  rw [mul_zero] at hmass
  filter_upwards [hmass.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have h := (φ n).abs_integral_density_mul_sub_le (c := fN i x Q2) (B := 2 * (C / x)) (hint n)
    (half_pos hε).le
    (fun y _ hy => by
      have h1 := hδG (x := y) (by rwa [Real.dist_eq])
      rw [Real.dist_eq, hG1] at h1
      exact h1.le)
    (fun y hy => (abs_sub _ _).trans (by linarith [hGM y hy]))
  rw [Real.dist_eq, convolve_perNucleon_eq_integral_indicator (φ n) fN i Q2 hxA]
  linarith

/-- **The ratio tends to one in the point-mass limit.** As nucleon momentum distributions
concentrate at `y = 1`, the modification ratio `R^A = f^A / f^N` of the nucleon convolution tends
to one at every `x ∈ (0, 1)` where `f^N(x) ≠ 0`, for a free density continuous on `(0, 1)` and
bounded on `[x / A, 1)`. -/
theorem tendsto_modificationRatio_convolve {ι : Type*} {l : Filter ι}
    {φ : ι → NucleonMomentumDistribution nuc}
    (hφ : ∀ δ > 0, Tendsto (fun n => ∫ y in {y | δ ≤ |y - 1|}, (φ n).density y) l (𝓝 0))
    (fN : Pdf Flavor) (i : Flavor) {x : ℝ} (Q2 : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn (fN i · Q2) (Ioo 0 1)) {C : ℝ}
    (hC : ∀ z ∈ Ico (x / nuc.massNumber) 1, |fN i z Q2| ≤ C) (h0 : fN i x Q2 ≠ 0) :
    Tendsto (fun n => ((φ n).convolve fN).modificationRatio fN i x Q2) l (𝓝 1) := by
  simp only [NuclearPdf.modificationRatio_def]
  simpa only [div_self h0] using
    (tendsto_convolve_perNucleon hφ fN i Q2 hx hc hC).div_const (fN i x Q2)

end NucleonMomentumDistribution

end EpsilonEridani.Particles.Parton.PDF
