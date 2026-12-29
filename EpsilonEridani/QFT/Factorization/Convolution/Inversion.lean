/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Strip
public import EpsilonEridani.Mathematics.Analysis.Mellin.InversionExtensions
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Uniqueness

/-!
# Uniqueness and inversion of collinear Mellin moments

A complete vertical line of convergent Mellin moments determines a real density up to null sets
on the momentum-fraction interval. If its transform is also integrable along that line, the
inverse Mellin integral recovers the density almost everywhere, and pointwise at interior
points of continuity. A function that is known only on the line, and agrees there with the
transform, can be inverted in the same way. These facts allow the recovery of densities from
moment-space evolution.

The bridge to the half-line transform uses `mellinDis_eq_mellin_indicator`. Uniqueness uses
TauCeti's `MellinConvergent.ae_eq_of_mellin_eq_on_verticalLine`; inversion uses Mathlib's
`mellinInv_mellin_eq` and its almost-everywhere extension.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace EpsilonEridani.QFT.Factorization.Convolution

variable {f g : ℝ → ℝ} {σ : ℝ}

/-- Two densities whose Mellin transforms converge and agree on a common vertical line
are equal almost everywhere on the momentum-fraction interval. -/
theorem MellinDisConvergent.ae_eq_of_mellinDis_eq_on_verticalLine
    (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ)
    (h : EqOn (mellinDis f) (mellinDis g) {N : ℂ | N.re = σ}) :
    f =ᵐ[volume.restrict (Ioc 0 1)] g := by
  have hf' := mellinDisConvergent_iff_mellinConvergent_indicator.mp hf
  have hg' := mellinDisConvergent_iff_mellinConvergent_indicator.mp hg
  have hae := hf'.ae_eq_of_mellin_eq_on_verticalLine hg' (fun N hN => by
    rw [← mellinDis_eq_mellin_indicator, ← mellinDis_eq_mellin_indicator]
    exact h hN)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hxmem
  simpa only [indicator_of_mem hxmem, ofReal_inj] using hx

/-- Equality of the vertical line of moments is equivalent to equality almost everywhere
on the momentum-fraction interval, provided the transforms converge on the line. -/
theorem MellinDisConvergent.mellinDis_eq_on_verticalLine_iff
    (hf : MellinDisConvergent f σ) (hg : MellinDisConvergent g σ) :
    EqOn (mellinDis f) (mellinDis g) {N : ℂ | N.re = σ} ↔
      f =ᵐ[volume.restrict (Ioc 0 1)] g := by
  refine ⟨hf.ae_eq_of_mellinDis_eq_on_verticalLine hg, fun h N _ => ?_⟩
  exact mellinDis_congr_ae h N

/-- Along a vertical line of absolute convergence and with integrable transform on that line,
Mellin inversion recovers the complexification of the real density almost everywhere on the
momentum-fraction interval. -/
theorem MellinDisConvergent.mellinInv_mellinDis_ae_eq
    (hf : MellinDisConvergent f σ) (hF : VerticalIntegrable (mellinDis f) σ) :
    mellinInv σ (mellinDis f) =ᵐ[volume.restrict (Ioc 0 1)] fun x => (f x : ℂ) := by
  rw [funext (mellinDis_eq_mellin_indicator f)] at hF ⊢
  have hae := (mellinDisConvergent_iff_mellinConvergent_indicator.mp hf).mellinInv_mellin_ae_eq hF
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hxmem
  simpa only [indicator_of_mem hxmem] using hx

/-- If a function `F` agrees with the Mellin transform of a density on a vertical line of absolute
convergence and is integrable along it, then the inverse Mellin integral of `F` recovers the
density almost everywhere on the momentum-fraction interval. This is the form in which moments
that are known only on the line, such as evolved moments, are inverted. -/
theorem MellinDisConvergent.mellinInv_ae_eq_of_eqOn_verticalLine {F : ℂ → ℂ}
    (hf : MellinDisConvergent f σ) (hFf : EqOn F (mellinDis f) {N : ℂ | N.re = σ})
    (hF : VerticalIntegrable F σ) :
    mellinInv σ F =ᵐ[volume.restrict (Ioc 0 1)] fun x => (f x : ℂ) := by
  have hline (y : ℝ) : F (σ + y * I) = mellinDis f (σ + y * I) := hFf (by simp)
  have hinv : mellinInv σ F = mellinInv σ (mellinDis f) :=
    funext fun _ => TauCeti.mellinInv_congr_ae (.of_forall hline)
  rw [hinv]
  exact hf.mellinInv_mellinDis_ae_eq (by simpa only [VerticalIntegrable, hline] using hF)

/-- At every interior point of continuity, the inverse Mellin integral gives the actual
density value. At `1`, the zero extension can be discontinuous even if the density is
continuous on the unit interval. -/
theorem MellinDisConvergent.mellinInv_mellinDis_eq
    (hf : MellinDisConvergent f σ) (hF : VerticalIntegrable (mellinDis f) σ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hfx : ContinuousAt f x) :
    mellinInv σ (mellinDis f) x = (f x : ℂ) := by
  rw [funext (mellinDis_eq_mellin_indicator f)] at hF ⊢
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ioc (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ioc_self
  have hc : ContinuousAt ((Ioc 0 1).indicator fun y => (f y : ℂ)) x :=
    (continuous_ofReal.continuousAt.comp hfx).congr <|
      hmem.mono fun y hy => (indicator_of_mem hy _).symm
  rw [mellinInv_mellin_eq σ _ hx.1
    (mellinDisConvergent_iff_mellinConvergent_indicator.mp hf) hF hc,
    indicator_of_mem (Ioo_subset_Ioc_self hx)]

end EpsilonEridani.QFT.Factorization.Convolution
