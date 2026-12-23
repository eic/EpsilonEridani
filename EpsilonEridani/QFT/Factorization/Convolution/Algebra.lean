/-
Copyright (c) 2026 Wouter Deconinck, Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck, Joseph Tooby-Smith
-/
module

public import EpsilonEridani.Mathematics.TailIntegral
public import EpsilonEridani.QFT.Factorization.Convolution.Collinear
public import EpsilonEridani.QFT.Factorization.Convolution.Strip
public import TauCeti.Analysis.MellinTransform.Convolution

/-!

# The Mellin convolution on the momentum-fraction interval

This module defines the Mellin convolution of two densities on the momentum-fraction interval,
```
(f ⊗ g) (x) = ∫_x^1 (dy / y) f y * g (x / y),   0 < x ≤ 1,
```
extended by zero outside `(0,1]`, as a binary operation `mellinConv` on functions `ℝ → ℝ`. It
proves support, commutativity, bilinearity and positivity of that operation, the absence of a
unit, and the Mellin convolution theorem. Pointwise additivity requires integrability at the
point, while closure under convolution and the convolution theorem require convergence of both
transforms at the index.

`mellinConv f g` is the collinear convolution `convolveAt (collinearKernel g) f` of
`EpsilonEridani.QFT.Factorization.Convolution.Collinear`, truncated to `(0,1]` by
`Set.indicator` (`mellinConv_apply_eq_convolveAt_of_mem`). The truncation is what makes it a
binary operation on densities supported in the unit interval: the untruncated
`convolveAt (collinearKernel g) f x` need not vanish for `x ≤ 0`. Only the values of `f` and `g`
on `(0,1]` enter `mellinConv f g`, so no support hypothesis is needed in any statement below.

The value at `x = 0` is set to zero rather than to the integral: at `x = 0` the integrand is
`f y * g 0 / y`, which is not symmetric in `f` and `g`, and commutativity would fail there.

## Main results

- `mellinConv_apply_of_mem`: the defining integral on `(0,1]`.
- `support_mellinConv_subset`: the convolution is supported in `(0,1]`.
- `mellinConv_comm`: commutativity, with no hypothesis on `f` or `g`.
- `IsCollinearKernel.convolveAt_eq_mellinConv_of_mem`: a collinear kernel convolves as `mellinConv`.
- `mellinConv_congr_of_eqOn`, `mellinConv_congr_ae`: only the almost-everywhere classes on
  `(0,1]` enter the convolution, using `TauCeti.mellinConv_congr_ae` for the latter.
- `mellinConv_smul_left`, `mellinConv_neg_left`, `mellinConv_add_left_apply`,
  `mellinConv_sub_left_apply` and their right-hand versions: bilinearity, additivity requiring
  integrability at the point.
- `mellinConv_apply_nonneg`, `abs_mellinConv_le`: positivity and absolute value domination.
- `not_mellinConv_indicator_one_ae_eq`: no function is a unit for `mellinConv`, even almost
  everywhere on `(0,1]` and even against the single density `1` on `(0,1]`. The unit of the
  convolution is the distribution `δ(1 - x)`, which is not a function.
- `not_exists_forall_mellinConv_ae_eq_of_mellinDisConvergent`: no convolution identity exists
  on the weighted integrable densities at any real index, even almost everywhere on `(0,1]`.
- `mellinDis_mellinConv`: the Mellin transform of `mellinConv f g` is the product of the
  transforms, by restriction of `TauCeti.hasMellin_mellinConv`, with convergence on the
  intersection of the individual strips (`MellinDisConvergent.mellinConv`).
- `mellinDis_convolveAt`, `moment_convolveAt`, `mellinMoment_convolveAt`: the corresponding
  convolution theorem for the collinear integral operator and the natural-moment corollaries.

## Implementation notes

Mathlib's `MeasureTheory.mlconvolution` is a convolution on a multiplicative group for
`ℝ≥0∞`-valued functions; it does not cover real-valued densities on the bounded interval, whose
convolution is not a group convolution because `(0,1]` is only a monoid.

## References

- F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.

-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

/-- The Mellin convolution on the momentum-fraction interval,
`mellinConv f g x = ∫_x^1 (dy / y) f y * g (x / y)` for `x ∈ (0,1]` and `0` otherwise. It is the
collinear convolution `convolveAt (collinearKernel g) f` truncated to `(0,1]`; use
`mellinConv_apply_of_mem` for the integral and `mellinConv_apply_eq_zero_of_notMem` outside
`(0,1]`. -/
def mellinConv (f g : ℝ → ℝ) : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (convolveAt (collinearKernel g) f)

/-- Outside `(0,1]` the Mellin convolution vanishes. -/
theorem mellinConv_apply_eq_zero_of_notMem (f g : ℝ → ℝ) {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) :
    mellinConv f g x = 0 :=
  indicator_of_notMem hx _

/-- On `(0,1]` the Mellin convolution is the collinear convolution of `f` against the kernel of
`g`. -/
theorem mellinConv_apply_eq_convolveAt_of_mem (f g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    mellinConv f g x = convolveAt (collinearKernel g) f x :=
  indicator_of_mem hx _

/-- On `(0,1]` the collinear convolution agrees almost everywhere with the Mellin convolution. -/
theorem convolveAt_collinearKernel_ae_eq_mellinConv (C f : ℝ → ℝ) :
    convolveAt (collinearKernel C) f =ᵐ[volume.restrict (Ioc 0 1)] mellinConv f C := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact (mellinConv_apply_eq_convolveAt_of_mem f C hx).symm

/-- The Mellin convolution is supported in `(0,1]`. -/
theorem support_mellinConv_subset (f g : ℝ → ℝ) :
    Function.support (mellinConv f g) ⊆ Ioc (0 : ℝ) 1 :=
  support_indicator_subset

/-- The defining integral of the Mellin convolution on `(0,1]`:
`mellinConv f g x = ∫_{[x,1]} f y * g (x / y) / y dy`. -/
theorem mellinConv_apply_of_mem (f g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    mellinConv f g x = ∫ y in Icc x 1, f y * g (x / y) / y := by
  have hsub : Icc x 1 = Icc 0 1 ∩ Icc x 1 :=
    (inter_eq_right.mpr (Icc_subset_Icc_left hx.1.le)).symm
  rw [mellinConv_apply_eq_convolveAt_of_mem f g hx, convolveAt]
  rw [hsub, ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  by_cases hxz : x ≤ z
  · simp only [indicator_of_mem (mem_Icc.mpr ⟨hxz, hz.2⟩), integrand,
      collinearKernel_of_mem g (hx.1.trans_le hxz) hxz]
    ring
  · simp only [indicator_of_notMem fun h : z ∈ Icc x 1 => hxz h.1, integrand,
      collinearKernel_of_lt g (not_le.mp hxz), zero_mul]

/-- **Commutativity** of the Mellin convolution. No integrability hypothesis is needed. -/
theorem mellinConv_comm (f g : ℝ → ℝ) : mellinConv f g = mellinConv g f := by
  ext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [mellinConv_apply_of_mem _ _ hx]
    refine (setIntegral_congr_fun measurableSet_Icc fun y _ => ?_).trans
      ((setIntegral_Icc_comp_div_div (fun u => g u * f (x / u)) hx.1).trans
        (setIntegral_congr_fun measurableSet_Icc fun y _ => ?_)) <;>
    simp only [smul_eq_mul, div_div_cancel₀ hx.1.ne'] <;> ring
  · simp only [mellinConv_apply_eq_zero_of_notMem _ _ hx]

/-- A collinear kernel with coefficient function `b` convolves as the Mellin convolution with
`b` on `(0,1]`. -/
theorem IsCollinearKernel.convolveAt_eq_mellinConv_of_mem {K : Kernel} {b : ℝ → ℝ}
    (h : IsCollinearKernel K b) (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    convolveAt K g x = mellinConv b g x := by
  rw [h.convolveAt_eq, ← mellinConv_apply_eq_convolveAt_of_mem _ _ hx, mellinConv_comm]

/-- The Mellin convolution depends only on the values of its arguments on `(0,1]`. -/
theorem mellinConv_congr_of_eqOn {f f' g g' : ℝ → ℝ} (hf : EqOn f f' (Ioc (0 : ℝ) 1))
    (hg : EqOn g g' (Ioc (0 : ℝ) 1)) : mellinConv f g = mellinConv f' g' := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [mellinConv_apply_of_mem _ _ hx, mellinConv_apply_of_mem _ _ hx]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have hy0 : 0 < y := hx.1.trans_le hy.1
    rw [hf ⟨hy0, hy.2⟩, hg ⟨div_pos hx.1 hy0, (div_le_one hy0).mpr hy.1⟩]
  · rw [mellinConv_apply_eq_zero_of_notMem _ _ hx, mellinConv_apply_eq_zero_of_notMem _ _ hx]

/-- The Mellin convolution is homogeneous in its left argument. No integrability hypothesis is
needed. -/
@[simp]
theorem mellinConv_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    mellinConv (c • f) g = c • mellinConv f g := by
  ext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [Pi.smul_apply, mellinConv_apply_of_mem _ _ hx, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    ring
  · simp [mellinConv_apply_eq_zero_of_notMem _ _ hx]

/-- The Mellin convolution is homogeneous in its right argument. -/
@[simp]
theorem mellinConv_smul_right (c : ℝ) (f g : ℝ → ℝ) :
    mellinConv f (c • g) = c • mellinConv f g := by
  simp only [mellinConv_comm f, mellinConv_smul_left]

/-- The Mellin convolution with the zero density on the left vanishes. -/
@[simp]
theorem mellinConv_zero_left (g : ℝ → ℝ) : mellinConv 0 g = 0 := by
  simpa using mellinConv_smul_left 0 0 g

/-- The Mellin convolution with the zero density on the right vanishes. -/
@[simp]
theorem mellinConv_zero_right (f : ℝ → ℝ) : mellinConv f 0 = 0 := by
  rw [mellinConv_comm, mellinConv_zero_left]

/-- The Mellin convolution commutes with negation of its left argument. -/
@[simp]
theorem mellinConv_neg_left (f g : ℝ → ℝ) : mellinConv (-f) g = -mellinConv f g := by
  simpa using mellinConv_smul_left (-1) f g

/-- The Mellin convolution commutes with negation of its right argument. -/
@[simp]
theorem mellinConv_neg_right (f g : ℝ → ℝ) : mellinConv f (-g) = -mellinConv f g := by
  simp only [mellinConv_comm f, mellinConv_neg_left]

/-- The Mellin convolution is additive in its left argument at a point `x`, provided both
convolution integrands are integrable when `x ∈ (0,1]`. -/
theorem mellinConv_add_left_apply {f₁ f₂ g : ℝ → ℝ} {x : ℝ}
    (h₁ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f₁ y * g (x / y) / y) (Icc x 1))
    (h₂ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f₂ y * g (x / y) / y) (Icc x 1)) :
    mellinConv (f₁ + f₂) g x = mellinConv f₁ g x + mellinConv f₂ g x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [mellinConv_apply_of_mem _ _ hx, ← integral_add (h₁ hx) (h₂ hx)]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [Pi.add_apply]
    ring
  · simp only [mellinConv_apply_eq_zero_of_notMem _ _ hx, add_zero]

/-- The Mellin convolution is additive in its right argument at a point `x`, provided both
convolution integrands are integrable when `x ∈ (0,1]`. -/
theorem mellinConv_add_right_apply {f g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f y * g₁ (x / y) / y) (Icc x 1))
    (h₂ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f y * g₂ (x / y) / y) (Icc x 1)) :
    mellinConv f (g₁ + g₂) x = mellinConv f g₁ x + mellinConv f g₂ x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [mellinConv_apply_of_mem _ _ hx, ← integral_add (h₁ hx) (h₂ hx)]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [Pi.add_apply]
    ring
  · simp only [mellinConv_apply_eq_zero_of_notMem _ _ hx, add_zero]

/-- The Mellin convolution is subtractive in its left argument at a point `x`, provided both
convolution integrands are integrable when `x ∈ (0,1]`. -/
theorem mellinConv_sub_left_apply {f₁ f₂ g : ℝ → ℝ} {x : ℝ}
    (h₁ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f₁ y * g (x / y) / y) (Icc x 1))
    (h₂ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f₂ y * g (x / y) / y) (Icc x 1)) :
    mellinConv (f₁ - f₂) g x = mellinConv f₁ g x - mellinConv f₂ g x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [mellinConv_apply_of_mem _ _ hx, ← integral_sub (h₁ hx) (h₂ hx)]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [Pi.sub_apply]
    ring
  · simp only [mellinConv_apply_eq_zero_of_notMem _ _ hx, sub_zero]

/-- The Mellin convolution is subtractive in its right argument at a point `x`, provided both
convolution integrands are integrable when `x ∈ (0,1]`. -/
theorem mellinConv_sub_right_apply {f g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f y * g₁ (x / y) / y) (Icc x 1))
    (h₂ : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn (fun y => f y * g₂ (x / y) / y) (Icc x 1)) :
    mellinConv f (g₁ - g₂) x = mellinConv f g₁ x - mellinConv f g₂ x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [mellinConv_apply_of_mem _ _ hx, ← integral_sub (h₁ hx) (h₂ hx)]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [Pi.sub_apply]
    ring
  · simp only [mellinConv_apply_eq_zero_of_notMem _ _ hx, sub_zero]

/-- **Positivity.** The Mellin convolution of two densities that are non-negative on `(0,1]` is
non-negative. This is what carries a positivity constraint through a factorization formula. -/
theorem mellinConv_apply_nonneg {f g : ℝ → ℝ} (hf : ∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ f y)
    (hg : ∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ g y) (x : ℝ) : 0 ≤ mellinConv f g x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [mellinConv_apply_of_mem f g hx]
    refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
    have hy0 : 0 < y := hx.1.trans_le hy.1
    exact div_nonneg (mul_nonneg (hf y ⟨hy0, hy.2⟩)
      (hg _ ⟨div_pos hx.1 hy0, (div_le_one hy0).mpr hy.1⟩)) hy0.le
  · rw [mellinConv_apply_eq_zero_of_notMem f g hx]

/-- Against the constant density `1` on `(0,1]`, the Mellin convolution is the tail integral
`∫_x^1 e y / y dy`. -/
theorem mellinConv_indicator_one_apply_of_mem (e : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    mellinConv e ((Ioc (0 : ℝ) 1).indicator 1) x = ∫ y in Icc x 1, e y / y := by
  rw [mellinConv_apply_of_mem _ _ hx]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hy0 : 0 < y := hx.1.trans_le hy.1
  have hxy : x / y ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx.1 hy0, (div_le_one hy0).mpr hy.1⟩
  simp only [indicator_of_mem hxy, Pi.one_apply, mul_one]

/-- The Mellin convolution of the monomial `y ^ (n + 1)` with the density `1` on `(0,1]`:
`∫_x^1 y ^ n dy = (1 - x ^ (n + 1)) / (n + 1)` for `x ∈ (0,1]`. -/
theorem mellinConv_pow_succ_indicator_one_apply_of_mem (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    mellinConv (fun y => y ^ (n + 1)) ((Ioc (0 : ℝ) 1).indicator 1) x =
      (1 - x ^ (n + 1)) / (n + 1) := by
  have hy : ∀ y ∈ Icc x 1, y ^ (n + 1) / y = y ^ n := fun y hy => by
    rw [pow_succ, mul_div_cancel_right₀ _ (hx.1.trans_le hy.1).ne']
  rw [mellinConv_indicator_one_apply_of_mem _ hx, setIntegral_congr_fun measurableSet_Icc hy,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2, integral_pow, one_pow]

/-- **No function is a unit for the Mellin convolution**, not even almost everywhere on `(0,1]`
and not even against the single density `1` on `(0,1]`: for every `e : ℝ → ℝ`,
`e ⊗ 1_{(0,1]}` differs from `1_{(0,1]}` on a set of positive measure in `(0,1]`. The unit of the
convolution is the distribution `δ(1 - x)`, which is not a function. -/
theorem not_mellinConv_indicator_one_ae_eq (e : ℝ → ℝ) :
    ¬ mellinConv e ((Ioc (0 : ℝ) 1).indicator 1)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (Ioc (0 : ℝ) 1).indicator 1 := by
  intro hae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((tendsto_setIntegral_Icc_nhdsLT (fun y => e y / y) 1).eventually_ne zero_ne_one)
  have hab : max l 0 < 1 := max_lt hl one_pos
  refine (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
    (measure_mono_null (fun x hx => ?_) (ae_iff.mp hae))
  have hx01 : x ∈ Ioc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt hx.1, hx.2.le⟩
  simp only [mem_ofPred_eq, not_imp]
  refine ⟨hx01, fun hx' => hsub ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩ ?_⟩
  rw [← mellinConv_indicator_one_apply_of_mem e hx01, hx']
  simp only [indicator_of_mem hx01, Pi.one_apply]

/-- For every real weight index the weighted integrable densities have no convolution identity,
even if it is only required to act as the identity almost everywhere on supported densities. -/
theorem not_exists_forall_mellinConv_ae_eq_of_mellinDisConvergent (σ : ℝ) :
    ¬ ∃ e : ℝ → ℝ, ∀ f : ℝ → ℝ, MellinDisConvergent f σ →
      Function.support f ⊆ Icc 0 1 → mellinConv e f =ᵐ[volume.restrict (Ioc 0 1)] f := by
  rintro ⟨e, he⟩
  let a := 1 - σ
  let f := (Ioc (0 : ℝ) 1).indicator fun x => x ^ a
  have hf : MellinDisConvergent (fun x => x ^ a) σ := by
    apply mellinDisConvergent_rpow_iff.mpr
    simp only [Complex.ofReal_re, a]
    linarith
  have hf_eq : f =ᵐ[volume.restrict (Ioc 0 1)] fun x => x ^ a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact indicator_of_mem hx _
  have heq := he f ((mellinDisConvergent_congr_ae hf_eq).mpr hf)
    (support_indicator_subset.trans Ioc_subset_Icc_self)
  -- Multiplying a density by a power transfers the putative identity to the constant density.
  apply not_mellinConv_indicator_one_ae_eq (fun y => e y * y ^ (-a))
  filter_upwards [heq, hf_eq, ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hfx hxmem
  have hconv : mellinConv e f x = x ^ a *
      mellinConv (fun y => e y * y ^ (-a)) ((Ioc (0 : ℝ) 1).indicator 1) x := by
    rw [mellinConv_apply_of_mem _ _ hxmem, mellinConv_indicator_one_apply_of_mem _ hxmem,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have hypos := hxmem.1.trans_le hy.1
    have hxy : x / y ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hxmem.1 hypos, (div_le_one hypos).mpr hy.1⟩
    have hfy : f (x / y) = (x / y) ^ a := indicator_of_mem hxy _
    rw [hfy, Real.div_rpow hxmem.1.le hypos.le, Real.rpow_neg hypos.le]
    ring
  rw [hconv, hfx] at hx
  rw [indicator_of_mem hxmem, Pi.one_apply]
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hxmem.1 a).ne' (hx.trans (mul_one _).symm)

/-- The absolute value of a convolution is bounded pointwise by the convolution of the
absolute values. -/
theorem abs_mellinConv_le (f g : ℝ → ℝ) (x : ℝ) :
    |mellinConv f g x| ≤ mellinConv (fun y => |f y|) (fun y => |g y|) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [mellinConv_apply_of_mem _ _ hx, mellinConv_apply_of_mem _ _ hx, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hx.1.le.trans hy.1)]
  · simp [mellinConv_apply_eq_zero_of_notMem _ _ hx]

/-- On the positive half-line, the collinear convolution is TauCeti's Mellin convolution of
both densities restricted to `(0,1]` and extended by zero. -/
theorem ofReal_mellinConv_eq_tauCetiMellinConv_indicator (f g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (mellinConv f g x : ℂ) = TauCeti.mellinConv
      ((Ioc 0 1).indicator fun y => (f y : ℂ)) ((Ioc 0 1).indicator fun y => (g y : ℂ)) x := by
  rw [TauCeti.mellinConv_def, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (s := Icc x 1) (fun y hy => hx.trans_le hy.1)]
  · have h : (∫ y in Icc x 1, (Ioc 0 1).indicator (fun y => (f y : ℂ)) y *
          (Ioc 0 1).indicator (fun y => (g y : ℂ)) (x / y) / (y : ℂ)) =
        ∫ y in Icc x 1, ((f y * g (x / y) / y : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      have hypos := hx.trans_le hy.1
      rw [indicator_of_mem (show y ∈ Ioc 0 1 from ⟨hypos, hy.2⟩),
        indicator_of_mem (show x / y ∈ Ioc 0 1 from ⟨div_pos hx hypos,
          (div_le_one hypos).mpr hy.1⟩)]
      simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [h, integral_complex_ofReal]
    by_cases hx1 : x ≤ 1
    · rw [mellinConv_apply_of_mem f g ⟨hx, hx1⟩]
    · simp [mellinConv_apply_eq_zero_of_notMem f g (fun h => hx1 h.2), Icc_eq_empty hx1]
  · intro y hy
    by_cases hy1 : y ≤ 1
    · have hxy : y < x := lt_of_not_ge fun h => hy.2 ⟨h, hy1⟩
      have hdiv : 1 < x / y := (lt_div_iff₀ hy.1).2 (by simpa using hxy)
      rw [indicator_of_notMem (show x / y ∉ Ioc 0 1 from fun h => hdiv.not_ge h.2),
        mul_zero, zero_div]
    · rw [indicator_of_notMem (show y ∉ Ioc 0 1 from fun h => hy1 h.2), zero_mul, zero_div]

/-- The convolution depends only on the almost-everywhere classes of its two inputs on
`(0,1]`. It is independent of the choice of representatives even pointwise. -/
theorem mellinConv_congr_ae {f f' g g' : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Ioc 0 1)] f')
    (hg : g =ᵐ[volume.restrict (Ioc 0 1)] g') : mellinConv f g = mellinConv f' g' := by
  have hind {u v : ℝ → ℝ} (h : u =ᵐ[volume.restrict (Ioc 0 1)] v) :
      (Ioc 0 1).indicator (fun y => (u y : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
        (Ioc 0 1).indicator (fun y => (v y : ℂ)) := by
    rw [← ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    exact h.mono fun y hy => congrArg Complex.ofReal hy
  funext x
  by_cases hx : 0 < x
  · apply Complex.ofReal_injective
    rw [ofReal_mellinConv_eq_tauCetiMellinConv_indicator f g hx,
      ofReal_mellinConv_eq_tauCetiMellinConv_indicator f' g' hx]
    exact TauCeti.mellinConv_congr_ae (hind hf) (hind hg) hx
  · simp only [mellinConv_apply_eq_zero_of_notMem _ _ (fun h => hx h.1)]

/-- The weighted integrable densities are closed under Mellin convolution, and their transforms
multiply at every index in the intersection of their strips of absolute convergence. The
half-line result is `TauCeti.hasMellin_mellinConv`. -/
private theorem hasMellin_mellinConv {f g : ℝ → ℝ} {N : ℂ}
    (hf : MellinDisConvergent f N) (hg : MellinDisConvergent g N) :
    HasMellin (fun x => (mellinConv f g x : ℂ)) N (mellinDis f N * mellinDis g N) := by
  have h := TauCeti.hasMellin_mellinConv
    (mellinDisConvergent_iff_mellinConvergent_indicator.mp hf)
    (mellinDisConvergent_iff_mellinConvergent_indicator.mp hg)
  rw [← mellinDis_eq_mellin_indicator, ← mellinDis_eq_mellin_indicator] at h
  have heq : EqOn (fun x => (mellinConv f g x : ℂ))
      (TauCeti.mellinConv ((Ioc 0 1).indicator fun y => (f y : ℂ))
        ((Ioc 0 1).indicator fun y => (g y : ℂ))) (Ioi 0) :=
    fun x hx => ofReal_mellinConv_eq_tauCetiMellinConv_indicator f g hx
  refine ⟨?_, ?_⟩
  · exact (integrableOn_congr_fun (fun (x : ℝ) hx => congrArg ((x : ℂ) ^ (N - 1) • ·) (heq hx))
      measurableSet_Ioi).mpr h.1
  · exact (setIntegral_congr_fun measurableSet_Ioi fun (x : ℝ) hx =>
      congrArg ((x : ℂ) ^ (N - 1) • ·) (heq hx)).trans h.2

/-- Absolute convergence on the common strip is preserved by Mellin convolution. -/
theorem MellinDisConvergent.mellinConv {f g : ℝ → ℝ} {N : ℂ}
    (hf : MellinDisConvergent f N) (hg : MellinDisConvergent g N) :
    MellinDisConvergent (mellinConv f g) N :=
  mellinDisConvergent_iff_mellinConvergent_of_support_subset
    ((support_mellinConv_subset f g).trans Ioc_subset_Iic_self) |>.mpr
      (hasMellin_mellinConv hf hg).1

/-- The Mellin transform of a convolution is the product of the transforms on the intersection
of the strips of convergence. -/
theorem mellinDis_mellinConv {f g : ℝ → ℝ} {N : ℂ}
    (hf : MellinDisConvergent f N) (hg : MellinDisConvergent g N) :
    mellinDis (mellinConv f g) N = mellinDis f N * mellinDis g N := by
  rw [mellinDis_eq_mellin_of_support_subset
    ((support_mellinConv_subset f g).trans Ioc_subset_Iic_self)]
  exact (hasMellin_mellinConv hf hg).2

/-- The collinear convolution has Mellin transform equal to the product of the individual
transforms on their common convergence strip. -/
theorem mellinDis_convolveAt {C f : ℝ → ℝ} {N : ℂ}
    (hC : MellinDisConvergent C N) (hf : MellinDisConvergent f N) :
    mellinDis (convolveAt (collinearKernel C) f) N = mellinDis C N * mellinDis f N := by
  rw [mellinDis_congr_ae (convolveAt_collinearKernel_ae_eq_mellinConv C f) N,
    mellinConv_comm f C]
  exact mellinDis_mellinConv hC hf

/-- The collinear convolution is commutative in moment space at every index, by commutativity
on `(0,1]`. -/
theorem mellinDis_convolveAt_comm (C f : ℝ → ℝ) (N : ℂ) :
    mellinDis (convolveAt (collinearKernel C) f) N
      = mellinDis (convolveAt (collinearKernel f) C) N := by
  rw [mellinDis_congr_ae (convolveAt_collinearKernel_ae_eq_mellinConv C f) N,
    mellinDis_congr_ae (convolveAt_collinearKernel_ae_eq_mellinConv f C) N, mellinConv_comm f C]

/-- The natural moment of a Mellin convolution is the product of the corresponding moments
of its factors when both converge absolutely at index `n + 1`. -/
theorem moment_mellinConv (f g : ℝ → ℝ) (n : ℕ)
    (hf : MellinDisConvergent f ((n : ℂ) + 1))
    (hg : MellinDisConvergent g ((n : ℂ) + 1)) :
    (∫ x in Ioc (0 : ℝ) 1, x ^ n * mellinConv f g x)
      = (∫ u in Ioc (0 : ℝ) 1, u ^ n * f u) * ∫ z in Ioc (0 : ℝ) 1, z ^ n * g z := by
  have h := mellinDis_mellinConv hf hg
  rw [mellinDis_natCast_add_one_eq_ofReal, mellinDis_natCast_add_one_eq_ofReal,
    mellinDis_natCast_add_one_eq_ofReal] at h
  exact_mod_cast h

/-- **Natural moments multiply.** At integer index the convolution theorem is an identity between
real integrals, with no complex analysis in the statement:
`∫_{(0,1]} x ^ n (C ⊗ f) (x) dx = (∫_{(0,1]} u ^ n C u du) * (∫_{(0,1]} z ^ n f z dz)`.
This is the form used by the sum rules (`n = 0` for number, `n = 1` for momentum) and by DGLAP in
moment space. -/
theorem moment_convolveAt (C f : ℝ → ℝ) (n : ℕ)
    (hC : MellinDisConvergent C ((n : ℂ) + 1))
    (hf : MellinDisConvergent f ((n : ℂ) + 1)) :
    (∫ x in Set.Ioc (0 : ℝ) 1, x ^ n * convolveAt (collinearKernel C) f x)
      = (∫ u in Set.Ioc (0 : ℝ) 1, u ^ n * C u) * ∫ z in Set.Ioc (0 : ℝ) 1, z ^ n * f z := by
  rw [integral_congr_ae ((convolveAt_collinearKernel_ae_eq_mellinConv C f).mono
    fun x hx => congrArg (x ^ n * ·) hx), mellinConv_comm f C]
  exact moment_mellinConv C f n hC hf

/-- The natural-moment convolution theorem in terms of the repository's `mellinMoment`, which is
the form the sum-rule and evolution interfaces consume. Note the index shift: `mellinMoment ... n`
appears against the weight `x ^ n`, i.e. at Mellin index `n + 1`. -/
theorem mellinMoment_convolveAt {Flavor : Type} (C : ℝ → ℝ)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ)
    (hC : MellinDisConvergent C ((n : ℂ) + 1))
    (hf : MellinDisConvergent (fun x => f i x Q2) ((n : ℂ) + 1)) :
    (∫ x in Set.Ioc (0 : ℝ) 1, x ^ n * convolveAt (collinearKernel C) (fun z => f i z Q2) x)
      = (∫ u in Set.Ioc (0 : ℝ) 1, u ^ n * C u)
        * EpsilonEridani.Particles.Parton.PDF.mellinMoment f n i Q2 := by
  rw [moment_convolveAt C (fun x => f i x Q2) n hC hf]
  congr 1
  simp only [EpsilonEridani.Particles.Parton.PDF.mellinMoment]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]

end Convolution
end Factorization
end QFT
end EpsilonEridani
