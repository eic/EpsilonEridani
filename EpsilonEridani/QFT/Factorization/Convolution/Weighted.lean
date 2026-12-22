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
  simp only [mellinDis_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at hprod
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
  have hN' : N.re = σ := hN
  have hfN : MellinDisConvergent f N := mellinDisConvergent_iff_re.mpr (hN'.symm ▸ hf)
  have hgN : MellinDisConvergent g N := mellinDisConvergent_iff_re.mpr (hN'.symm ▸ hg)
  have hhN : MellinDisConvergent h N := mellinDisConvergent_iff_re.mpr (hN'.symm ▸ hh)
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
  have hN' : N.re = σ := hN
  have hfN : MellinDisConvergent f N := mellinDisConvergent_iff_re.mpr (hN'.symm ▸ hf)
  have hgN : MellinDisConvergent g N := mellinDisConvergent_iff_re.mpr (hN'.symm ▸ hg)
  have hhN : MellinDisConvergent h N := mellinDisConvergent_iff_re.mpr (hN'.symm ▸ hh)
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

end EpsilonEridani.QFT.Factorization.Convolution
