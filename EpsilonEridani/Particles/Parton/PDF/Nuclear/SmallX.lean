/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Convolution
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Regions
import EpsilonEridani.Mathematics.Analysis.Convex.SpecificFunctions.BasicExtensions
import EpsilonEridani.QFT.Factorization.Convolution.SmallX
import TauCeti.Topology.Algebra.Order.Field

/-!
# The small-`x` limit of the modification ratio of the nucleon convolution

In the nucleon convolution model with bound nucleons identical to free ones
(`NuclearPdf.ConvolutionRepresentation`), the nuclear density is
`f^A(x) = ∫_x^A φ_A(y) f^N(x / y) dy / y`, with `φ_A` the probability density of the light-cone
momentum fraction `y` of the struck nucleon. This file computes the modification ratio
`R^A = f^A / f^N` as `x → 0⁺` and shows how little depletion the model allows there.

Let the free density grow like a power, `x f^N(x) ≈ c x ^ (-a)` with `c ≠ 0`. Then
(`ConvolutionRepresentation.tendsto_modificationRatio_nhdsGT_zero`)

`R^A(x) → ∫_0^A y ^ a φ_A(y) dy` as `x → 0⁺`,

a fractional moment of the nucleon momentum distribution. If the nucleons carry all the nuclear
momentum (`NucleonMomentumDistribution.NucleonsCarryAllMomentum`), the moments of order zero and
one are both one, and convexity constrains the moment of order `a`:

* For `a < 0`, a density less singular than `1 / x` such as a valence density, and for `1 < a`, the
  moment exceeds one
  (`NucleonsCarryAllMomentum.one_lt_integral_rpow_mul_density_of_neg_or_one_lt`).
  The ratio is then above one near `x = 0`, and there is no shadowing on any interval `(0, x₁)`
  (`ConvolutionRepresentation.not_shadowing_of_neg_or_one_lt`).
* For `0 ≤ a ≤ 1`, the range of sea-quark and gluon densities, the moment is at least
  `⟨y²⟩ ^ (a - 1)`, where `⟨y²⟩ = ∫_0^A y ^ 2 φ_A(y) dy > 1`
  (`NucleonsCarryAllMomentum.rpow_integral_sq_mul_density_le_integral_rpow_mul_density`). A
  ratio that is at most `r` at arbitrarily small `x` therefore satisfies `⟨y²⟩ ^ (a - 1) ≤ r`
  (`ConvolutionRepresentation.rpow_integral_sq_mul_density_le_of_frequently_modificationRatio_le`)
  and `1 - r ≤ (1 - a) (⟨y²⟩ - 1)`
  (`ConvolutionRepresentation.one_sub_le_of_frequently_modificationRatio_le`).

Since the mean of `y` is one, `⟨y²⟩ - 1` is the variance of the light-cone fraction: the small-`x`
depletion is at most the spread of the nucleon momenta. In a Fermi gas with Fermi momentum `k_F`
this spread is of order `k_F² / (5 M_N²)`, one or two per cent for `k_F ≈ 0.26 GeV`, whereas the
suppression measured in heavy nuclei is several times larger. These numbers identify the size of the
effect and enter no statement below. For a spread of this size, shadowing of the observed depth is
out of reach of a convolution with unmodified nucleons that carry all the momentum.

## Main results

* `NucleonLightConeDistribution.tendsto_rpow_mul_convolve_perNucleon_nhdsGT_zero`: the small-`x`
  power of the free density survives the convolution, with its coefficient multiplied by
  `∫_0^A y ^ a φ_A(y) dy`.
* `ConvolutionRepresentation.tendsto_modificationRatio_nhdsGT_zero`: the small-`x` limit
  of the modification ratio.
* `ConvolutionRepresentation.not_shadowing_of_neg_or_one_lt`,
  `ConvolutionRepresentation.rpow_integral_sq_mul_density_le_of_frequently_modificationRatio_le`,
  `ConvolutionRepresentation.one_sub_le_of_frequently_modificationRatio_le`: the
  obstruction to small-`x` depletion.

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
open QFT.Factorization.Convolution

namespace NucleonLightConeDistribution

variable {nuc : Nucleus} (φ : NucleonLightConeDistribution nuc) {Flavor : Type}

/-- **The nucleon convolution preserves a small-`x` power.** Let `z ^ (a + 1) f^N(z)` be bounded on
`(0, 1)` and tend to `c` as `z → 0⁺`, and let the moment of order `a` of the light-cone distribution
`φ_A` converge. Then `x ^ (a + 1) f^A(x)`, with `f^A` the convolution of `φ_A` and `f^N`, tends to
`(∫_0^A y ^ a φ_A(y) dy) c` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_convolve_perNucleon_nhdsGT_zero (fN : Pdf Flavor) (i : Flavor)
    (Q2 : ℝ) {a c C : ℝ}
    (hφ : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ z ∈ Ioo (0 : ℝ) 1, |z ^ (a + 1) * fN i z Q2| ≤ C)
    (hc : Tendsto (fun z => z ^ (a + 1) * fN i z Q2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x => x ^ (a + 1) * (φ.convolve fN).perNucleon i x Q2) (𝓝[>] 0)
      (𝓝 ((∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y) * c)) := by
  set A : ℝ := (nuc.massNumber : ℝ) with hA_def
  have hA : 0 < A := nuc.cast_massNumber_pos
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (φ.intervalIntegrable_rpow_mul_unitDensity_iff.2 hφ)
  have hdiv : Tendsto (fun x : ℝ => x / A) (𝓝[>] 0) (𝓝[>] 0) :=
    (TauCeti.tendsto_const_mul_nhdsGT_zero (inv_pos.2 hA)).congr (inv_mul_eq_div A)
  have h := ((tendsto_rpow_mul_mellinConv_nhdsGT_zero hint hm hC hc).comp hdiv).const_mul (A ^ a)
  rw [← mul_assoc, ← intervalIntegral.integral_of_le zero_le_one,
    φ.rpow_mul_integral_rpow_mul_unitDensity] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have := (Real.rpow_pos_of_pos hA a).ne'
  rw [Function.comp_apply, convolve_perNucleon, Real.div_rpow (le_of_lt hx) hA.le,
    Real.rpow_add_one hA.ne', ← hA_def]
  field_simp

end NucleonLightConeDistribution

namespace NuclearPdf.ConvolutionRepresentation

variable {nuc : Nucleus} {Flavor : Type} {f : NuclearPdf nuc Flavor}
  {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} {i : Flavor} {Q2 a c C : ℝ}

/-- **The small-`x` limit of the modification ratio.** Under the nucleon convolution representation,
let `x ^ (a + 1) f^N(x)` be bounded on `(0, 1)` and tend to `c ≠ 0` as `x → 0⁺`, and let the moment
of order `a` of the nucleon momentum distribution `φ_A` converge. Then the modification ratio
`f^A / f^N` tends to that moment, `∫_0^A y ^ a φ_A(y) dy`, as `x → 0⁺`. -/
theorem tendsto_modificationRatio_nhdsGT_zero (h : f.ConvolutionRepresentation φ fN)
    (hφa : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0) :
    Tendsto (f.modificationRatio fN i · Q2) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y)) := by
  obtain rfl := (f.convolutionRepresentation_iff φ fN).1 h
  have hlim :=
    (φ.tendsto_rpow_mul_convolve_perNucleon_nhdsGT_zero fN i Q2 hφa hm hC hc).div hc hc0
  rw [mul_div_cancel_right₀ _ hc0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Pi.div_apply, modificationRatio_def,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx (a + 1)).ne']

/-- **No shadowing outside the exponents `0 ≤ a ≤ 1`.** Under the nucleon convolution representation
with nucleons that carry all the nuclear momentum, let `x ^ (a + 1) f^N(x)` be bounded on `(0, 1)`
and tend to `c ≠ 0` as `x → 0⁺`, with `a < 0` or `1 < a`, and let the moment of order `a` of the
nucleon momentum distribution converge. Then the modification ratio shows shadowing on no interval
`(0, x₁)`. -/
theorem not_shadowing_of_neg_or_one_lt (h : f.ConvolutionRepresentation φ fN)
    (hφ : φ.NucleonsCarryAllMomentum) (ha : a < 0 ∨ 1 < a)
    (hφa : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0)
    {x₁ : ℝ} (hx₁ : 0 < x₁) : ¬Shadowing (f.modificationRatio fN i · Q2) x₁ := fun hs => by
  obtain ⟨x, hx1, hx⟩ := (((h.tendsto_modificationRatio_nhdsGT_zero hφa hm hC hc hc0).eventually
    (lt_mem_nhds (hφ.one_lt_integral_rpow_mul_density_of_neg_or_one_lt ha hφa))).and
    (Ioo_mem_nhdsGT hx₁)).exists
  exact ((shadowing_iff _ _).1 hs x hx).not_gt hx1

/-- **The obstruction to small-`x` depletion.** Under the nucleon convolution representation with
nucleons that carry all the nuclear momentum, let `x ^ (a + 1) f^N(x)` be bounded on `(0, 1)` and
tend to `c ≠ 0` as `x → 0⁺`, with `0 ≤ a ≤ 1`. If the modification ratio is at most `r` at
arbitrarily small `x`, then `r` is at least `⟨y²⟩ ^ (a - 1)`, with `⟨y²⟩` the second moment of the
nucleon momentum distribution. -/
theorem rpow_integral_sq_mul_density_le_of_frequently_modificationRatio_le
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0)
    {r : ℝ} (hr : ∃ᶠ x in 𝓝[>] 0, f.modificationRatio fN i x Q2 ≤ r) :
    (∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) ^ (a - 1) ≤ r :=
  have hφa := φ.intervalIntegrable_rpow_mul_density ha0
  (hφ.rpow_integral_sq_mul_density_le_integral_rpow_mul_density ha1 hφa).trans
    (le_of_tendsto_of_frequently (h.tendsto_modificationRatio_nhdsGT_zero hφa hm hC hc hc0) hr)

/-- **The depth of the small-`x` depletion is bounded by the spread of the nucleon momenta.** Under
the hypotheses of `rpow_integral_sq_mul_density_le_of_frequently_modificationRatio_le`, a
modification ratio that is at most `r` at arbitrarily small `x` satisfies
`1 - r ≤ (1 - a) (⟨y²⟩ - 1)`, where `⟨y²⟩ - 1` is the variance of the light-cone momentum fraction
of the nucleons. -/
theorem one_sub_le_of_frequently_modificationRatio_le
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0)
    {r : ℝ} (hr : ∃ᶠ x in 𝓝[>] 0, f.modificationRatio fN i x Q2 ≤ r) :
    1 - r ≤ (1 - a) * ((∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) - 1) := by
  have hle := h.rpow_integral_sq_mul_density_le_of_frequently_modificationRatio_le hφ ha0 ha1 hm hC
    hc hc0 hr
  have hB := one_add_mul_self_le_rpow_one_add_of_nonpos
    (s := (∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) - 1)
    (by linarith [hφ.one_lt_integral_sq_mul_density]) (sub_nonpos.2 ha1)
  rw [add_sub_cancel] at hB
  linarith

end NuclearPdf.ConvolutionRepresentation

end EpsilonEridani.Particles.Parton.PDF
