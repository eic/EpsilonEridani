/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Algebra
public import EpsilonEridani.QFT.Factorization.Convolution.Inversion

/-!
# The weighted integrable Mellin convolution algebra

For a real index `σ`, the densities with `MellinDisConvergent f σ` are integrable with
weight `x ^ (σ - 1)` on `(0,1]`. Ordinary Mellin convolution preserves this space.
The convolution theorem and the uniqueness of the Mellin transform on a vertical line
establish associativity and distributivity on the almost-everywhere classes. The weighted
`L¹` estimate makes convolution against a fixed regular kernel a bounded operation, a
necessary property for the regular parts of the collinear evolution generator.

The pointwise associativity theorem in `Convolution.Assoc` uses joint integrability at a
specified momentum fraction. Here the algebra laws on almost-everywhere classes follow
from absolute convergence of the two or three individual transforms on one common line.

The transform product uses `TauCeti.hasMellin_mellinConv` on the half-line via
`mellinDis_mellinConv`, and uniqueness uses
`MellinDisConvergent.ae_eq_of_mellinDis_eq_on_verticalLine`.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani.QFT.Factorization.Convolution

variable {f g h : ℝ → ℝ} {σ : ℝ}

/-- The weighted `L¹` norm of the convolution is at most the product of the weighted norms.
The integrability of the convolution is `MellinDisConvergent.mellinConv`. -/
theorem integral_rpow_mul_abs_mellinConv_le (hf : MellinDisConvergent f σ)
    (hg : MellinDisConvergent g σ) :
    (∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |mellinConv f g x|) ≤
      (∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |f x|) *
      (∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |g x|) := by
  have hprod := mellinDis_mellinConv hf.abs hg.abs
  simp only [mellinDis_ofReal_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at hprod
  rw [← hprod]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx => ?_
  · simpa only [Complex.ofReal_re] using
      mellinDisConvergent_iff_integrableOn_rpow_mul.mp (hf.mellinConv hg).abs
  · simpa only [Complex.ofReal_re] using
      mellinDisConvergent_iff_integrableOn_rpow_mul.mp (hf.abs.mellinConv hg.abs)
  · exact mul_le_mul_of_nonneg_left (abs_mellinConv_le f g x) (Real.rpow_nonneg hx.1.le _)

/-- Associativity on the weighted `L¹` space: if all three transforms converge on one common
vertical line, the two iterated convolutions agree almost everywhere. -/
theorem mellinConv_assoc_ae (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ)
    (hh : MellinDisConvergent h σ) :
    mellinConv (mellinConv f g) h =ᵐ[volume.restrict (Ioc 0 1)] mellinConv f (mellinConv g h) := by
  apply ((hf.mellinConv hg).mellinConv hh).ae_eq_of_mellinDis_eq_on_verticalLine
    (hf.mellinConv (hg.mellinConv hh))
  intro N hN
  have hfN : MellinDisConvergent f N := hf.of_re_le_re (by rw [Complex.ofReal_re, hN])
  have hgN : MellinDisConvergent g N := hg.of_re_le_re (by rw [Complex.ofReal_re, hN])
  have hhN : MellinDisConvergent h N := hh.of_re_le_re (by rw [Complex.ofReal_re, hN])
  simp only [mellinDis_mellinConv (hfN.mellinConv hgN) hhN,
    mellinDis_mellinConv hfN (hgN.mellinConv hhN), mellinDis_mellinConv hfN hgN,
    mellinDis_mellinConv hgN hhN, mul_assoc]

/-- Left distributivity of Mellin convolution on the weighted `L¹` space. -/
theorem mellinConv_add_left_ae (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ)
    (hh : MellinDisConvergent h σ) :
    mellinConv (fun x => f x + g x) h =ᵐ[volume.restrict (Ioc 0 1)]
      fun x => mellinConv f h x + mellinConv g h x := by
  apply ((hf.add hg).mellinConv hh).ae_eq_of_mellinDis_eq_on_verticalLine
    ((hf.mellinConv hh).add (hg.mellinConv hh))
  intro N hN
  have hfN : MellinDisConvergent f N := hf.of_re_le_re (by rw [Complex.ofReal_re, hN])
  have hgN : MellinDisConvergent g N := hg.of_re_le_re (by rw [Complex.ofReal_re, hN])
  have hhN : MellinDisConvergent h N := hh.of_re_le_re (by rw [Complex.ofReal_re, hN])
  rw [mellinDis_mellinConv (hfN.add hgN) hhN,
    mellinDis_add f g N hfN hgN, mellinDis_add _ _ N (hfN.mellinConv hhN) (hgN.mellinConv hhN),
    mellinDis_mellinConv hfN hhN, mellinDis_mellinConv hgN hhN, add_mul]

/-- Right distributivity of Mellin convolution on the weighted `L¹` space. -/
theorem mellinConv_add_right_ae (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ)
    (hh : MellinDisConvergent h σ) :
    mellinConv f (fun x => g x + h x) =ᵐ[volume.restrict (Ioc 0 1)]
      fun x => mellinConv f g x + mellinConv f h x := by
  rw [mellinConv_comm f (fun x => g x + h x), mellinConv_comm f g, mellinConv_comm f h]
  exact mellinConv_add_left_ae hg hh hf

/-- Left distributivity over subtraction of Mellin convolution on the weighted `L¹` space. -/
theorem mellinConv_sub_left_ae (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ)
    (hh : MellinDisConvergent h σ) :
    mellinConv (fun x => f x - g x) h =ᵐ[volume.restrict (Ioc 0 1)]
      fun x => mellinConv f h x - mellinConv g h x := by
  simpa only [Pi.neg_apply, mellinConv_neg_left, ← sub_eq_add_neg] using
    mellinConv_add_left_ae hf hg.neg hh

/-- Right distributivity over subtraction of Mellin convolution on the weighted `L¹` space. -/
theorem mellinConv_sub_right_ae (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ)
    (hh : MellinDisConvergent h σ) :
    mellinConv f (fun x => g x - h x) =ᵐ[volume.restrict (Ioc 0 1)]
      fun x => mellinConv f g x - mellinConv f h x := by
  rw [mellinConv_comm f (fun x => g x - h x), mellinConv_comm f g, mellinConv_comm f h]
  exact mellinConv_sub_left_ae hg hh hf

end EpsilonEridani.QFT.Factorization.Convolution
