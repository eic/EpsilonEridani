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

/-!
# The small-`x` limit of the modification ratio of the nucleon convolution

In the nucleon convolution model with bound nucleons identical to free ones
(`NuclearPdf.ConvolutionRepresentation`), the nuclear density is
`f^A(x) = ∫_x^A φ_A(y) f^N(x / y) dy / y`, with `φ_A` the probability density of the light-cone
momentum fraction `y` of the struck nucleon. This file computes the modification ratio
`R^A = f^A / f^N` as `x → 0⁺` and shows how little depletion the model allows there.

Let the free density grow like a power, `x f^N(x) ≈ c x ^ (-a)` with `c ≠ 0`. Then
(`NuclearPdf.ConvolutionRepresentation.tendsto_modificationRatio_nhdsGT_zero`)

`R^A(x) → ∫_0^A y ^ a φ_A(y) dy` as `x → 0⁺`,

a fractional moment of the nucleon momentum distribution. If the nucleons carry all the nuclear
momentum (`NucleonMomentumDistribution.NucleonsCarryAllMomentum`), the moments of order zero and
one are both one, and convexity constrains the moment of order `a`:

* For `a < 0`, a density less singular than `1 / x` such as a valence density, and for `1 < a`, the
  moment exceeds one. The ratio is then above one near `x = 0`, and there is no shadowing on any
  interval `(0, x₁)` (`NuclearPdf.ConvolutionRepresentation.not_shadowing`).
* For `0 ≤ a ≤ 1`, the range of sea-quark and gluon densities, the moment is at least
  `⟨y²⟩ ^ (a - 1)`, where `⟨y²⟩ = ∫_0^A y ^ 2 φ_A(y) dy ≥ 1`. A ratio that is at most `r` at
  arbitrarily small `x` therefore satisfies `⟨y²⟩ ^ (a - 1) ≤ r`
  (`NuclearPdf.ConvolutionRepresentation.rpow_sub_one_le_of_frequently_modificationRatio_le`)
  and `1 - r ≤ (1 - a) (⟨y²⟩ - 1)`
  (`NuclearPdf.ConvolutionRepresentation.one_sub_le_of_frequently_modificationRatio_le`).

Since the mean of `y` is one, `⟨y²⟩ - 1` is the variance of the light-cone fraction: the small-`x`
depletion is at most the spread of the nucleon momenta. In a Fermi gas with Fermi momentum `k_F`
this spread is of order `k_F² / (5 M_N²)`, one or two per cent for `k_F ≈ 0.26 GeV`, whereas the
suppression measured in heavy nuclei is several times larger. These numbers identify the size of the
effect and enter no statement below. For a spread of this size, shadowing of the observed depth is
out of reach of a convolution with unmodified nucleons that carry all the momentum.

## Main results

* `NucleonLightConeDistribution.tendsto_rpow_mul_convolve_perNucleon`: the small-`x` power of the
  free density survives the convolution, with its coefficient multiplied by `∫_0^A y ^ a φ_A(y) dy`.
* `NuclearPdf.ConvolutionRepresentation.tendsto_modificationRatio_nhdsGT_zero`: the small-`x` limit
  of the modification ratio.
* `NucleonMomentumDistribution.NucleonsCarryAllMomentum.rpow_integral_sq_le_integral_rpow`,
  `NucleonMomentumDistribution.NucleonsCarryAllMomentum.one_lt_integral_rpow`: the bounds on the
  fractional moments.
* `NuclearPdf.ConvolutionRepresentation.not_shadowing`,
  `NuclearPdf.ConvolutionRepresentation.rpow_sub_one_le_of_frequently_modificationRatio_le`,
  `NuclearPdf.ConvolutionRepresentation.one_sub_le_of_frequently_modificationRatio_le`: the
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

/-- The moments of natural order of a nucleon light-cone distribution converge. -/
theorem intervalIntegrable_pow_mul_density (n : ℕ) :
    IntervalIntegrable (fun y => y ^ n * φ.density y) volume 0 nuc.massNumber :=
  φ.intervalIntegrable_density.continuousOn_mul (continuous_pow n).continuousOn

/-- The moments of non-negative real order of a nucleon light-cone distribution converge. -/
theorem intervalIntegrable_rpow_mul_density {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber :=
  φ.intervalIntegrable_density.continuousOn_mul (Real.continuous_rpow_const ha).continuousOn

/-- **The nucleon convolution preserves a small-`x` power.** Let `z ^ (a + 1) f^N(z)` be bounded on
`(0, 1)` and tend to `c` as `z → 0⁺`, and let the moment of order `a` of the light-cone distribution
`φ_A` converge. Then `x ^ (a + 1) f^A(x)`, with `f^A` the convolution of `φ_A` and `f^N`, tends to
`(∫_0^A y ^ a φ_A(y) dy) c` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ) {a c C : ℝ}
    (hφ : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ z ∈ Ioo (0 : ℝ) 1, |z ^ (a + 1) * fN i z Q2| ≤ C)
    (hc : Tendsto (fun z => z ^ (a + 1) * fN i z Q2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x => x ^ (a + 1) * (φ.convolve fN).perNucleon i x Q2) (𝓝[>] 0)
      (𝓝 ((∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y) * c)) := by
  set A : ℝ := (nuc.massNumber : ℝ) with hA_def
  have hA : 0 < A := nuc.cast_massNumber_pos
  -- Transport the moment of `φ_A` to the unit-interval variable `u = y / A`.
  have hscale : ∀ u ∈ Ioc (0 : ℝ) 1, (A * u) ^ a * φ.unitDensity u =
      A ^ a * (u ^ a * φ.unitDensity u) := fun u hu => by
    rw [Real.mul_rpow hA.le hu.1.le, mul_assoc]
  have hint : IntegrableOn (fun u => u ^ a * φ.unitDensity u) (Ioc 0 1) := by
    have h := (IntervalIntegrable.comp_mul_left_iff (f := fun y => y ^ a * φ.density y)
      (a := 0) (b := A) hA.ne').2 hφ
    rw [zero_div, div_self hA.ne', intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    refine IntegrableOn.congr_fun (h.const_mul (A / A ^ a)) (fun u hu => ?_) measurableSet_Ioc
    have := (Real.rpow_pos_of_pos hA a).ne'
    simp only [unitDensity_apply, Real.mul_rpow hA.le hu.1.le, ← hA_def]
    field_simp
  have hmoment : ∫ y in (0 : ℝ)..A, y ^ a * φ.density y =
      A ^ a * ∫ u in Ioc (0 : ℝ) 1, u ^ a * φ.unitDensity u := by
    have h := φ.integral_comp_mul_mul_unitDensity (· ^ a) 0 1
    rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one] at h
    rw [← h, setIntegral_congr_fun measurableSet_Ioc hscale, integral_const_mul]
  have hdiv : Tendsto (fun x : ℝ => x / A) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.div_const A).tendsto' 0 0 (zero_div A)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx using div_pos hx hA⟩
  have h := ((tendsto_rpow_mul_mellinConv_nhdsGT_zero hint hm hC hc).comp hdiv).const_mul (A ^ a)
  rw [← mul_assoc, ← hmoment] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have := (Real.rpow_pos_of_pos hA a).ne'
  rw [Function.comp_apply, convolve_perNucleon, Real.div_rpow (le_of_lt hx) hA.le,
    Real.rpow_add_one hA.ne', ← hA_def]
  field_simp

end NucleonLightConeDistribution

namespace NucleonMomentumDistribution

variable {nuc : Nucleus} {φ : NucleonMomentumDistribution nuc}

/-- If the nucleons carry all the nuclear momentum, the second moment of their light-cone momentum
fraction is at least one, the square of the mean. -/
theorem NucleonsCarryAllMomentum.one_le_integral_sq (hφ : φ.NucleonsCarryAllMomentum) :
    1 ≤ ∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y := by
  have h0 := φ.intervalIntegrable_density
  have h1 : IntervalIntegrable (fun y => y * φ.density y) volume 0 nuc.massNumber := by
    simpa only [pow_one] using φ.intervalIntegrable_pow_mul_density 1
  have h2 := φ.intervalIntegrable_pow_mul_density 2
  have hle := intervalIntegral.integral_mono_on nuc.cast_massNumber_pos.le
    ((h1.const_mul 2).sub h0) h2 fun y _ => by
      nlinarith [mul_nonneg (sq_nonneg (y - 1)) (φ.density_nonneg y)]
  rw [intervalIntegral.integral_sub (h1.const_mul 2) h0, intervalIntegral.integral_const_mul,
    φ.nucleonsCarryAllMomentum_iff.1 hφ, φ.integral_density] at hle
  linarith

/-- **The lower bound on the fractional moments.** If the nucleons carry all the nuclear momentum,
the moment of order `a ≤ 1` of their light-cone momentum fraction is at least `⟨y²⟩ ^ (a - 1)`, with
`⟨y²⟩` the second moment. This is Jensen's inequality for the convex function `y ↦ y ^ (a - 1)` and
the probability density `y φ_A(y)`. -/
theorem NucleonsCarryAllMomentum.rpow_integral_sq_le_integral_rpow
    (hφ : φ.NucleonsCarryAllMomentum) {a : ℝ} (ha : a ≤ 1)
    (hint : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber) :
    (∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) ^ (a - 1) ≤
      ∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y := by
  set m := ∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y with hm_def
  have hm : 0 < m := one_pos.trans_le hφ.one_le_integral_sq
  have h1 : IntervalIntegrable (fun y => y * φ.density y) volume 0 nuc.massNumber := by
    simpa only [pow_one] using φ.intervalIntegrable_pow_mul_density 1
  have h2 := φ.intervalIntegrable_pow_mul_density 2
  -- The tangent line of `y ^ (a - 1)` at `y = m`, multiplied by `y`.
  have hpt : ∀ y : ℝ, 0 < y →
      m ^ (a - 1) * ((2 - a) * y + (a - 1) / m * y ^ 2) ≤ y ^ a := fun y hy => by
    have hB := one_add_mul_self_le_rpow_one_add_of_nonpos (s := y / m - 1)
      (by linarith [div_pos hy hm]) (sub_nonpos.2 ha)
    rw [add_sub_cancel, Real.div_rpow hy.le hm.le, le_div_iff₀ (Real.rpow_pos_of_pos hm _)] at hB
    calc m ^ (a - 1) * ((2 - a) * y + (a - 1) / m * y ^ 2)
        = (1 + (a - 1) * (y / m - 1)) * m ^ (a - 1) * y := by ring
      _ ≤ y ^ (a - 1) * y := mul_le_mul_of_nonneg_right hB hy.le
      _ = y ^ a := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo nuc.cast_massNumber_pos.le
    (((h1.const_mul (2 - a)).add (h2.const_mul ((a - 1) / m))).const_mul (m ^ (a - 1))) hint
    fun y hy => by
      have := mul_le_mul_of_nonneg_right (hpt y hy.1) (φ.density_nonneg y)
      linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h1.const_mul _)
    (h2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    φ.nucleonsCarryAllMomentum_iff.1 hφ, ← hm_def, div_mul_cancel₀ _ hm.ne'] at hle
  linarith

/-- **Moments of order below zero or above one exceed one.** If the nucleons carry all the nuclear
momentum, the moment of order `a < 0` or `1 < a` of their light-cone momentum fraction is larger
than one. The inequality is strict because a nucleon momentum distribution has a density, so `y` is
not concentrated at `y = 1`. -/
theorem NucleonsCarryAllMomentum.one_lt_integral_rpow
    (hφ : φ.NucleonsCarryAllMomentum) {a : ℝ} (ha : a < 0 ∨ 1 < a)
    (hint : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber) :
    1 < ∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y := by
  have hA : (0 : ℝ) ≤ nuc.massNumber := nuc.cast_massNumber_pos.le
  have h0 := φ.intervalIntegrable_density
  have h1 : IntervalIntegrable (fun y => y * φ.density y) volume 0 nuc.massNumber := by
    simpa only [pow_one] using φ.intervalIntegrable_pow_mul_density 1
  have hB : ∀ y : ℝ, 0 < y → y ≠ 1 → 1 - a + a * y < y ^ a := fun y hy hy1 => by
    have h : 1 + a * (y - 1) < (1 + (y - 1)) ^ a := ha.elim
      (one_add_mul_self_lt_rpow_one_add_of_neg (by linarith) (sub_ne_zero.2 hy1))
      (one_add_mul_self_lt_rpow_one_add (by linarith) (sub_ne_zero.2 hy1))
    rw [add_sub_cancel] at h
    linarith
  -- The integral of `(1 - a + a y) φ_A` is one, and it lies strictly below that of `y ^ a φ_A`.
  have hlin : IntervalIntegrable (fun y => (1 - a) * φ.density y + a * (y * φ.density y)) volume 0
      nuc.massNumber := (h0.const_mul _).add (h1.const_mul _)
  have hone : ∫ y in (0 : ℝ)..nuc.massNumber, ((1 - a) * φ.density y + a * (y * φ.density y)) =
      1 := by
    rw [intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      φ.integral_density, φ.nucleonsCarryAllMomentum_iff.1 hφ]
    ring
  have hne : ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) nuc.massNumber), y ≠ 1 :=
    ae_restrict_of_ae (Measure.ae_ne volume 1)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) nuc.massNumber)] fun y =>
      y ^ a * φ.density y - ((1 - a) * φ.density y + a * (y * φ.density y)) := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with y hy1 hy
    have := mul_le_mul_of_nonneg_right (hB y hy.1 hy1).le (φ.density_nonneg y)
    simp only [Pi.zero_apply]
    linarith
  rw [← hone, ← sub_pos, ← intervalIntegral.integral_sub hint hlin,
    intervalIntegral.integral_of_le hA]
  refine (integral_nonneg_of_ae hnn).lt_of_ne fun h => ?_
  -- Equality would force `φ_A = 0` almost everywhere, against its unit integral.
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA).1 (hint.sub hlin))).1 h.symm
  have hφ0 : φ.density =ᵐ[volume.restrict (Ioc (0 : ℝ) nuc.massNumber)] 0 := by
    filter_upwards [hz, hne, ae_restrict_mem measurableSet_Ioc] with y hyz hy1 hy
    simp only [Pi.zero_apply] at hyz ⊢
    have hfac : (y ^ a - (1 - a + a * y)) * φ.density y = 0 := by linarith
    exact (mul_eq_zero.1 hfac).resolve_left (sub_pos.2 (hB y hy.1 hy1)).ne'
  have h1' := φ.integral_density
  rw [intervalIntegral.integral_of_le hA, integral_congr_ae hφ0] at h1'
  simp at h1'

end NucleonMomentumDistribution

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
  have hlim := (φ.tendsto_rpow_mul_convolve_perNucleon fN i Q2 hφa hm hC hc).div hc hc0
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
theorem not_shadowing (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum)
    (ha : a < 0 ∨ 1 < a)
    (hφa : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0)
    {x₁ : ℝ} (hx₁ : 0 < x₁) : ¬Shadowing (f.modificationRatio fN i · Q2) x₁ := fun hs => by
  obtain ⟨x, hx1, hx⟩ := (((h.tendsto_modificationRatio_nhdsGT_zero hφa hm hC hc hc0).eventually
    (lt_mem_nhds (hφ.one_lt_integral_rpow ha hφa))).and (Ioo_mem_nhdsGT hx₁)).exists
  exact ((shadowing_iff _ _).1 hs x hx).not_gt hx1

/-- **The obstruction to small-`x` depletion.** Under the nucleon convolution representation with
nucleons that carry all the nuclear momentum, let `x ^ (a + 1) f^N(x)` be bounded on `(0, 1)` and
tend to `c ≠ 0` as `x → 0⁺`, with `0 ≤ a ≤ 1`. If the modification ratio is at most `r` at
arbitrarily small `x`, then `r` is at least `⟨y²⟩ ^ (a - 1)`, with `⟨y²⟩` the second moment of the
nucleon momentum distribution. -/
theorem rpow_sub_one_le_of_frequently_modificationRatio_le
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0)
    {r : ℝ} (hr : ∃ᶠ x in 𝓝[>] 0, f.modificationRatio fN i x Q2 ≤ r) :
    (∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) ^ (a - 1) ≤ r :=
  have hφa := φ.intervalIntegrable_rpow_mul_density ha0
  (hφ.rpow_integral_sq_le_integral_rpow ha1 hφa).trans
    (le_of_tendsto_of_frequently (h.tendsto_modificationRatio_nhdsGT_zero hφa hm hC hc hc0) hr)

/-- **The depth of the small-`x` depletion is bounded by the spread of the nucleon momenta.** Under
the hypotheses of `rpow_sub_one_le_of_frequently_modificationRatio_le`, a modification ratio
that is at most `r` at arbitrarily small `x` satisfies `1 - r ≤ (1 - a) (⟨y²⟩ - 1)`, where
`⟨y²⟩ - 1` is the variance of the light-cone momentum fraction of the nucleons. -/
theorem one_sub_le_of_frequently_modificationRatio_le
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : AEStronglyMeasurable (fN i · Q2) (volume.restrict (Ioo 0 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ (a + 1) * fN i x Q2| ≤ C)
    (hc : Tendsto (fun x => x ^ (a + 1) * fN i x Q2) (𝓝[>] 0) (𝓝 c)) (hc0 : c ≠ 0)
    {r : ℝ} (hr : ∃ᶠ x in 𝓝[>] 0, f.modificationRatio fN i x Q2 ≤ r) :
    1 - r ≤ (1 - a) * ((∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) - 1) := by
  have hle := h.rpow_sub_one_le_of_frequently_modificationRatio_le hφ ha0 ha1 hm hC hc hc0 hr
  have hB := one_add_mul_self_le_rpow_one_add_of_nonpos
    (s := (∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) - 1)
    (by linarith [hφ.one_le_integral_sq]) (sub_nonpos.2 ha1)
  rw [add_sub_cancel] at hB
  linarith

end NuclearPdf.ConvolutionRepresentation

end EpsilonEridani.Particles.Parton.PDF
