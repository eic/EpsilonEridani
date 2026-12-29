/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Convolution
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio

/-!
# The momentum-weighted modification ratio of the nucleon convolution

In the nucleon convolution model with bound nucleons identical to free ones
(`NuclearPdf.ConvolutionRepresentation`), the nuclear density is
`f^A(x) = ∫_x^A φ_A(y) f^N(x / y) dy / y` on `(0, A]`, and its moments over `(0, A]` are the
products of those of the nucleon momentum distribution `φ_A` and of the free density `f^N`. This
file derives what that implies for the modification ratio `R^A = f^A / f^N` on the free-nucleon
interval `(0, 1]`, separately for each flavour.

If `f^A` vanishes almost everywhere on the zero set of `f^N` in `(0, 1]`, then for every `n` for
which the `n`-th moment of `f^N` converges
(`NuclearPdf.ConvolutionRepresentation.integral_pow_mul_modificationRatio_sub_one`)

`∫_0^1 xⁿ f^N (R^A - 1) dx = (∫_0^A yⁿ φ_A dy - 1) ∫_0^1 xⁿ f^N dx - ∫_1^A xⁿ f^A dx`.

For `n = 1`, and if the nucleons carry all the nuclear momentum
(`NucleonMomentumDistribution.NucleonsCarryAllMomentum`), the first term vanishes: the
momentum-weighted deviation of the ratio from one is minus the momentum that the flavour carries
beyond `x = 1`
(`NuclearPdf.ConvolutionRepresentation.integral_mul_modificationRatio_sub_one`). For a free density
non-negative on `(0, 1]` the deviation is at most this
(`NuclearPdf.ConvolutionRepresentation.integral_mul_modificationRatio_sub_one_le`), hence at most
zero (`NuclearPdf.ConvolutionRepresentation.integral_mul_modificationRatio_sub_one_nonpos`), without
a condition on the zero set. There `R^A` is zero by the convention for division by zero, so nuclear
partons at a zero of `f^N` are not counted on the left-hand side.

The condition on the zero set is imposed almost everywhere, not at every point of `(0, 1]`: a free
density that is positive on `(0, 1)` and vanishes at `x = 1` satisfies it, although `f^A(1)` is in
general not zero.

The statements hold flavour by flavour and assume no sum rule for `f^N`. The crossing identity
`NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one` is summed over flavours and
assumes the momentum sum rules of the nucleus and of the reference, but not the convolution
representation.

## Main results

* `NuclearPdf.ConvolutionRepresentation.integral_pow_mul_perNucleon_zero_one`: the `n`-th moment of
  the nuclear density over `(0, 1]`.
* `NuclearPdf.ConvolutionRepresentation.integral_pow_mul_modificationRatio_sub_one`,
  `NuclearPdf.ConvolutionRepresentation.integral_pow_mul_modificationRatio_sub_one_le`: the
  `xⁿ`-weighted deviation of the modification ratio from one, and its bound for a non-negative free
  density.
* `NuclearPdf.ConvolutionRepresentation.integral_mul_modificationRatio_sub_one`,
  `NuclearPdf.ConvolutionRepresentation.integral_mul_modificationRatio_sub_one_le`,
  `NuclearPdf.ConvolutionRepresentation.integral_mul_modificationRatio_sub_one_nonpos`: the
  momentum-weighted case for nucleons that carry all the nuclear momentum.

## References

* L. L. Frankfurt and M. I. Strikman, *Hard nuclear processes and microscopic nuclear structure*,
  Phys. Rept. **160** (1988) 235.
* D. F. Geesaman, K. Saito and A. W. Thomas, *The nuclear EMC effect*,
  Ann. Rev. Nucl. Part. Sci. **45** (1995) 337.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Nuclei MeasureTheory Set
open QFT.Factorization.Convolution

namespace NuclearPdf

variable {nuc : Nucleus} {Flavor : Type} {f : NuclearPdf nuc Flavor}
  {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor}

/-- The integrand of a convergent natural moment of the nuclear density is integrable on the
free-nucleon interval `(0, 1]`. -/
private lemma intervalIntegrable_pow_mul_perNucleon_zero_one
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    IntervalIntegrable (fun x => x ^ n * f.perNucleon i x Q2) volume 0 1 :=
  (h.intervalIntegrable_pow_mul_perNucleon i Q2 n hf).mono_set (uIcc_subset_uIcc_left
    (by simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one]))

/-- The integrand of a convergent natural moment of the free density is integrable on `(0, 1]`. -/
private lemma intervalIntegrable_pow_mul_of_mellinDisConvergent {i : Flavor} {Q2 : ℝ} {n : ℕ}
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    IntervalIntegrable (fun x => x ^ n * fN i x Q2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (mellinDisConvergent_natCast_add_one_iff.1 hf)

/-- **The moments of the convolution over the free-nucleon interval.** Under the convolution
representation, the `n`-th moment of the nuclear density over `(0, 1]` is the product of the `n`-th
moments of the nucleon momentum distribution and of the free density, minus the part of the nuclear
moment beyond `x = 1`. -/
theorem ConvolutionRepresentation.integral_pow_mul_perNucleon_zero_one
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    ∫ x in (0 : ℝ)..1, x ^ n * f.perNucleon i x Q2 =
      (∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) * mellinMoment fN n i Q2 -
        ∫ x in (1 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 := by
  rw [eq_sub_iff_add_eq, ← h.integral_pow_mul_perNucleon i Q2 n hf]
  refine intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pow_mul_perNucleon_zero_one h i Q2 n hf)
    ((h.intervalIntegrable_pow_mul_perNucleon i Q2 n hf).mono_set (uIcc_subset_uIcc_right ?_))
  simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one]

/-- **The weighted deviation of the modification ratio in the convolution model.** Under the
convolution representation, if the nuclear density vanishes almost everywhere on the zero set of the
free density in `(0, 1]`, then
`∫_0^1 xⁿ f^N (R^A - 1) dx = (∫_0^A yⁿ φ_A dy - 1) ∫_0^1 xⁿ f^N dx - ∫_1^A xⁿ f^A dx`. -/
theorem ConvolutionRepresentation.integral_pow_mul_modificationRatio_sub_one
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1))
    (hsupp : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) :
    ∫ x in (0 : ℝ)..1, x ^ n * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      ((∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) - 1) * mellinMoment fN n i Q2 -
        ∫ x in (1 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 := by
  refine (NuclearPdf.integral_mul_modificationRatio_sub_one (w := fun x => x ^ n)
    (intervalIntegrable_pow_mul_perNucleon_zero_one h i Q2 n hf)
    (intervalIntegrable_pow_mul_of_mellinDisConvergent hf) ?_).trans ?_
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [hsupp] with x hx h0
    rw [hx h0, mul_zero]
  · rw [h.integral_pow_mul_perNucleon_zero_one i Q2 n hf,
      ← mellinMoment_eq_intervalIntegral fN n i Q2]
    ring

/-- **The bound on the weighted deviation in the convolution model.** Under the convolution
representation with a free density non-negative on `(0, 1]`, and with no condition on its zero set,
`∫_0^1 xⁿ f^N (R^A - 1) dx ≤ (∫_0^A yⁿ φ_A dy - 1) ∫_0^1 xⁿ f^N dx - ∫_1^A xⁿ f^A dx`. -/
theorem ConvolutionRepresentation.integral_pow_mul_modificationRatio_sub_one_le
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1))
    (hfN : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i z Q2) :
    ∫ x in (0 : ℝ)..1, x ^ n * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤
      ((∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) - 1) * mellinMoment fN n i Q2 -
        ∫ x in (1 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 := by
  refine (NuclearPdf.integral_mul_modificationRatio_sub_one_le (w := fun x => x ^ n) zero_le_one
    (intervalIntegrable_pow_mul_perNucleon_zero_one h i Q2 n hf)
    (intervalIntegrable_pow_mul_of_mellinDisConvergent hf) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (pow_nonneg hx.1.le n) (h.perNucleon_nonneg i x Q2 hfN)
  · rw [h.integral_pow_mul_perNucleon_zero_one i Q2 n hf,
      ← mellinMoment_eq_intervalIntegral fN n i Q2]
    ring

/-- **What the convolution representation cannot do.** Under the convolution representation with
nucleons that carry all the nuclear momentum, if the nuclear density vanishes almost everywhere on
the zero set of the free density in `(0, 1]`, the momentum-weighted deviation of the modification
ratio from one is minus the momentum the flavour carries beyond `x = 1`:
`∫_0^1 x f^N (R^A - 1) dx = -∫_1^A x f^A dx`. -/
theorem ConvolutionRepresentation.integral_mul_modificationRatio_sub_one
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 2)
    (hsupp : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) :
    ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      -∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  have h' := h.integral_pow_mul_modificationRatio_sub_one i Q2 1
    (by convert hf using 1; norm_num) hsupp
  simpa only [pow_one, φ.nucleonsCarryAllMomentum_iff.mp hφ, sub_self, zero_mul, zero_sub] using h'

/-- **The bound on the momentum-weighted deviation in the convolution model.** Under the
convolution representation with nucleons that carry all the nuclear momentum and a free density
non-negative on `(0, 1]`, the momentum-weighted deviation of the modification ratio from one is at
most minus the momentum the flavour carries beyond `x = 1`. -/
theorem ConvolutionRepresentation.integral_mul_modificationRatio_sub_one_le
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 2)
    (hfN : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i z Q2) :
    ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤
      -∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  have h' := h.integral_pow_mul_modificationRatio_sub_one_le i Q2 1
    (by convert hf using 1; norm_num) hfN
  simpa only [pow_one, φ.nucleonsCarryAllMomentum_iff.mp hφ, sub_self, zero_mul, zero_sub] using h'

/-- **The momentum-weighted deviation in the convolution model is not positive.** Under the
convolution representation with nucleons that carry all the nuclear momentum and a free density
non-negative on `(0, 1]`, `∫_0^1 x f^N (R^A - 1) dx ≤ 0` for each flavour. -/
theorem ConvolutionRepresentation.integral_mul_modificationRatio_sub_one_nonpos
    (h : f.ConvolutionRepresentation φ fN) (hφ : φ.NucleonsCarryAllMomentum) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 2)
    (hfN : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i z Q2) :
    ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤ 0 :=
  (h.integral_mul_modificationRatio_sub_one_le hφ i Q2 hf hfN).trans <| neg_nonpos.2 <|
    intervalIntegral.integral_nonneg nuc.one_le_cast_massNumber fun x hx =>
      mul_nonneg (zero_le_one.trans hx.1) (h.perNucleon_nonneg i x Q2 hfN)

end NuclearPdf

end EpsilonEridani.Particles.Parton.PDF
