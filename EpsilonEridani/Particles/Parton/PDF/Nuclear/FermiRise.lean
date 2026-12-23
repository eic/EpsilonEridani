/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.LargeX
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Convolution

/-!
# The Fermi rise of the nuclear modification ratio

In the nucleon convolution model (`NuclearPdf.ConvolutionRepresentation`) the nuclear density at
per-nucleon momentum fraction `x` is
`f^A(x) = ∫_x^A φ_A(y) f^N(x / y) dy / y`,
an average of the free-nucleon density `f^N` over the light-cone momentum fraction `y` of the
struck nucleon. When the nucleons carry momentum fraction above one with positive probability,
`∫_1^A φ_A > 0`, the numerator near `x = 1` samples `f^N` at `x / y` bounded away from one, where
`f^N` is positive, so `f^A` stays bounded below by a positive constant as `x → 1⁻`
(`NucleonMomentumDistribution.exists_pos_eventually_le_convolve_perNucleon`). The free density
in the denominator of the modification ratio `R^A = f^A / f^N` vanishes at `x = 1`, so the ratio
diverges there (`NuclearPdf.ConvolutionRepresentation.tendsto_modificationRatio_nhdsLT_one`).
For a free density behaving as `c (1 - x)^β` with `c, β > 0`
(`PDF.HasLargeXExponent`), this is
`NuclearPdf.ConvolutionRepresentation.tendsto_modificationRatio_nhdsLT_one_of_hasLargeXExponent`.

This is the rise of the ratio near the kinematic limit attributed to Fermi motion. It is derived
here from three named inputs: a support condition on `φ_A`, positivity and continuity of `f^N`
on `(0, 1)`, and the vanishing of `f^N` as `x → 1⁻`. It uses neither normalisation of the
momentum of `φ_A` (`NucleonMomentumDistribution.NucleonsCarryAllMomentum`) nor any sum rule.
Divergence implies that the ratio exceeds one on some interval `(x₄, 1)`, by
`Filter.Tendsto.eventually_gt_atTop`.

## Main results

* `NucleonMomentumDistribution.exists_pos_eventually_le_convolve_perNucleon`: the convolution
  is bounded below by a positive constant near `x = 1`.
* `NuclearPdf.ConvolutionRepresentation.tendsto_modificationRatio_nhdsLT_one`: under the
  convolution representation the modification ratio tends to `+∞` as `x → 1⁻`.
* `NuclearPdf.ConvolutionRepresentation.tendsto_modificationRatio_nhdsLT_one_of_hasLargeXExponent`:
  the same, for a free density with a positive large-`x` exponent.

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

variable {nuc : Nucleus} (φ : NucleonMomentumDistribution nuc) {Flavor : Type}

/-- **The convolution does not vanish at the endpoint.** If the nucleons carry momentum fraction
above one with positive probability, and the free density `f^N` is continuous and positive on
`(0, 1)` and bounded near `x = 1`, then the nuclear density `∫_x^A φ_A(y) f^N(x / y) dy / y` of
the convolution model is bounded below by a positive constant as `x → 1⁻`. -/
theorem exists_pos_eventually_le_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)
    (hφ : 0 < ∫ y in (1 : ℝ)..nuc.massNumber, φ.density y)
    (hc : ContinuousOn (fN i · Q2) (Ioo 0 1)) (hpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < fN i z Q2)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[<] 1) fun z => |fN i z Q2|) :
    ∃ δ > 0, ∀ᶠ x in 𝓝[<] 1, δ ≤ (φ.convolve fN).perNucleon i x Q2 := by
  set A : ℝ := (nuc.massNumber : ℝ)
  have hA0 : 0 < A := nuc.cast_massNumber_pos
  -- The mass number exceeds one, since otherwise the interval `(1, A]` is empty.
  have hA1 : 1 < A := by
    rcases (show (1 : ℝ) ≤ A from nuc.one_le_cast_massNumber).lt_or_eq with h | h
    · exact h
    · rw [← h, intervalIntegral.integral_same] at hφ
      exact absurd hφ (lt_irrefl 0)
  have hφi : ∀ a b, 0 ≤ a → b ≤ A → a ≤ b → IntegrableOn φ.density (Icc a b) := fun a b ha hb hab =>
    (intervalIntegrable_iff' (μ := volume)).1 (φ.intervalIntegrable_density.mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le ha (hab.trans hb)) (mem_uIcc_of_le (ha.trans hab) hb)))
      |>.mono_set (by rw [uIcc_of_le hab])
  -- Step 1: some `y₀ ∈ (1, A)` still has positive probability above it.
  obtain ⟨y₀, ⟨hy₀1, hy₀A⟩, hF⟩ : ∃ y₀ ∈ Ioo 1 A, 0 < ∫ y in y₀..A, φ.density y := by
    have hcont := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (a := 1) (b := A) (by rw [uIcc_of_le hA1.le]; exact hφi 1 A zero_le_one le_rfl hA1.le)
    rw [uIcc_of_le hA1.le] at hcont
    have ht := ((hcont 1 (left_mem_Icc.2 hA1.le)).tendsto).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hA1))
    exact (Eventually.and (Ioo_mem_nhdsGT hA1) (ht.eventually (lt_mem_nhds hφ))).exists
  -- Step 2: a positive lower bound `m` of `f^N` on `[1 / (2A), 1 / y₀] ⊆ (0, 1)`.
  have hK : Icc (1 / (2 * A)) (1 / y₀) ⊆ Ioo 0 1 := fun z hz =>
    ⟨lt_of_lt_of_le (by positivity) hz.1, hz.2.trans_lt ((div_lt_one (by linarith)).2 hy₀1)⟩
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (one_div_le_one_div_of_le (by linarith) (by linarith))) (hc.mono hK)
  have hm : 0 < fN i z₀ Q2 := hpos z₀ (hK hz₀)
  -- Step 3: a bound `C` on `|f^N|` on `[1 / (2A), 1)`.
  obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ Ico (1 / (2 * A)) 1, |fN i z Q2| ≤ C := by
    obtain ⟨C₁, hC₁⟩ := hb
    obtain ⟨b, hb1, hbC⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (eventually_map.1 hC₁)
    have hK' : Icc (1 / (2 * A)) (max b (1 / (2 * A))) ⊆ Ioo 0 1 := fun z hz =>
      ⟨lt_of_lt_of_le (by positivity) hz.1, hz.2.trans_lt (max_lt hb1 (by
        rw [div_lt_one (by positivity)]; linarith))⟩
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hK')
    refine ⟨max C₁ C₂, fun z hz => ?_⟩
    rcases le_or_gt z (max b (1 / (2 * A))) with h | h
    · exact (hC₂ z ⟨hz.1, h⟩).trans (le_max_right _ _)
    · exact (hbC ⟨(le_max_left _ _).trans_lt h, hz.2⟩).trans (le_max_left _ _)
  refine ⟨(∫ y in y₀..A, φ.density y) * (fN i z₀ Q2 / A), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x ⟨hx2, hx1⟩
  have hx0 : 0 < x := by linarith
  rw [φ.convolve_perNucleon_eq_integral fN i Q2 ⟨hx0, by linarith⟩]
  -- Step 4: the integrand is integrable on `[x, A]`, as `φ_A` times a bounded continuous factor.
  have hint : IntervalIntegrable (fun y => φ.density y * fN i (x / y) Q2 / y) volume x A := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp only [mul_div_assoc]
    refine ((hφi x A hx0.le le_rfl (by linarith)).mono_set Ioc_subset_Icc_self).mul_bdd
      (c := 2 * C) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div (hc.comp (continuousOn_const.div continuousOn_id
        fun y hy => (hx0.trans hy.1).ne') fun y hy => ?_) continuousOn_id
        fun y hy => (hx0.trans hy.1).ne'
      exact ⟨div_pos hx0 (hx0.trans hy.1), (div_lt_one (hx0.trans hy.1)).2 hy.1⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
      have hy0 : 0 < y := hx0.trans hy.1
      have hz : |fN i (x / y) Q2| ≤ C := hC _
        ⟨(div_le_div_iff₀ (by positivity) hy0).2 (by nlinarith [hy.2]),
          (div_lt_one hy0).2 hy.1⟩
      have hC0 : 0 ≤ C := (abs_nonneg _).trans hz
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2 * y by linarith [hy.1]) hC0]
  -- Step 5: drop the non-negative contribution of `[x, y₀]` and bound the rest from below.
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by linarith) hy₀A.le)))
    (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by linarith) hy₀A.le))),
    ← intervalIntegral.integral_mul_const]
  refine le_add_of_nonneg_of_le ?_ (intervalIntegral.integral_mono_on hy₀A.le
    (((φ.intervalIntegrable_density.mono_set (uIcc_subset_uIcc
      (mem_uIcc_of_le (by linarith) hy₀A.le) right_mem_uIcc))).mul_const _)
    (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by linarith) hy₀A.le)))
    fun y hy => ?_)
  · rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 < y := hx0.trans hy.1
    exact div_nonneg (mul_nonneg (φ.density_nonneg y)
      (hpos _ ⟨div_pos hx0 hy0, (div_lt_one hy0).2 hy.1⟩).le) hy0.le
  · have hy0 : 0 < y := by linarith [hy.1]
    have hle : fN i z₀ Q2 ≤ fN i (x / y) Q2 := hmin
      ⟨(div_le_div_iff₀ (by positivity) hy0).2 (by nlinarith [hy.2]),
        (div_le_div_iff₀ hy0 (by linarith)).2 (by nlinarith [hy.1])⟩
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (φ.density_nonneg y)
    calc fN i z₀ Q2 / A ≤ fN i z₀ Q2 / y := div_le_div_of_nonneg_left hm.le hy0 hy.2
      _ ≤ fN i (x / y) Q2 / y := div_le_div_of_nonneg_right hle hy0.le

end NucleonMomentumDistribution

namespace NuclearPdf

variable {nuc : Nucleus} {Flavor : Type} {f : NuclearPdf nuc Flavor}
  {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor}

/-- **The Fermi rise.** Under the nucleon convolution representation, if the nucleons carry
momentum fraction above one with positive probability, and the free density `f^N` is continuous
and positive on `(0, 1)` and vanishes as `x → 1⁻`, then the modification ratio `f^A / f^N`
tends to `+∞` as `x → 1⁻`. -/
theorem ConvolutionRepresentation.tendsto_modificationRatio_nhdsLT_one
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 : ℝ)
    (hφ : 0 < ∫ y in (1 : ℝ)..nuc.massNumber, φ.density y)
    (hc : ContinuousOn (fN i · Q2) (Ioo 0 1)) (hpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < fN i z Q2)
    (h0 : Tendsto (fN i · Q2) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (f.modificationRatio fN i · Q2) (𝓝[<] 1) atTop := by
  obtain rfl := (f.convolutionRepresentation_iff φ fN).1 h
  obtain ⟨δ, hδ, hle⟩ := φ.exists_pos_eventually_le_convolve_perNucleon fN i Q2 hφ hc hpos
    (by simpa only [abs_zero] using h0.abs.isBoundedUnder_le)
  have hpos' : ∀ᶠ x in 𝓝[<] 1, 0 < fN i x Q2 :=
    mem_of_superset (Ioo_mem_nhdsLT one_pos) hpos
  have h0' : Tendsto (fN i · Q2) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, hpos'⟩
  refine tendsto_atTop_mono' _ ?_ (h0'.inv_tendsto_nhdsGT_zero.const_mul_atTop hδ)
  filter_upwards [hle, hpos'] with x hx hx'
  rw [Pi.inv_apply, ← div_eq_mul_inv, modificationRatio_def]
  exact div_le_div_of_nonneg_right hx hx'.le

/-- **The Fermi rise for a free density with a positive large-`x` exponent.** Under the nucleon
convolution representation, if the nucleons carry momentum fraction above one with positive
probability, and the free density `f^N` is continuous and positive on `(0, 1)` and behaves as
`c (1 - x)^β` with `c, β > 0` as `x → 1⁻`, then the modification ratio tends to `+∞` as
`x → 1⁻`. -/
theorem ConvolutionRepresentation.tendsto_modificationRatio_nhdsLT_one_of_hasLargeXExponent
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 : ℝ)
    (hφ : 0 < ∫ y in (1 : ℝ)..nuc.massNumber, φ.density y)
    (hc : ContinuousOn (fN i · Q2) (Ioo 0 1)) (hpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < fN i z Q2)
    {β : ℝ} (hβ : 0 < β) (hN : HasLargeXExponent (fN i · Q2) β) :
    Tendsto (f.modificationRatio fN i · Q2) (𝓝[<] 1) atTop :=
  h.tendsto_modificationRatio_nhdsLT_one i Q2 hφ hc hpos (hN.tendsto_nhds_zero hβ)

end NuclearPdf

end EpsilonEridani.Particles.Parton.PDF
