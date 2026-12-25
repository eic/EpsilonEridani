/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Dini
import Mathlib.Analysis.Calculus.DSlope

/-!
# Mellin inversion for the forward BFKL sector

An impact-parameter-independent, azimuthally symmetric dipole amplitude has a profile `f` in
the squared size `s = ‖x - y‖²`. A mode in coordinate space has size dependence `s ^ γ`,
so its spectral coefficient is computed with `s ^ (-γ) ds / s`. This is Mathlib's
`mellin f (-γ)`. The inverse uses the line `γ = 1/2 + iν`, with measure `dν / (2π)`.

Symmetric truncations recover the profile at a Dini point, by TauCeti's
`tendsto_truncated_mellinInv_of_dini`. The Golec-Biernat-Wüsthoff initial condition has a convergent
transform throughout the fundamental strip and positive overlap at `γ = 1/2` at nonzero
saturation scale.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, chapter 3, for the BFKL
spectral representation, and Golec-Biernat and Wüsthoff, *Phys. Rev. D* **59** (1998) 014017,
for the initial profile.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace EpsilonEridani.QFT.SmallX

/-- The forward BFKL spectral coefficient of a squared-size profile `f` at exponent `γ`. -/
noncomputable def bfklMellin (f : ℝ → ℂ) (γ : ℂ) : ℂ :=
  mellin f (-γ)

/-- Mathlib's Mellin parameter has opposite sign to the BFKL exponent. -/
theorem bfklMellin_eq_mellin (f : ℝ → ℂ) (γ : ℂ) : bfklMellin f γ = mellin f (-γ) := (rfl)

/-- The forward transform integrates against `s ^ (-γ) ds / s` on the positive half-line. -/
theorem bfklMellin_def (f : ℝ → ℂ) (γ : ℂ) :
    bfklMellin f γ = ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-γ - 1) * f s := (rfl)

variable {f : ℝ → ℂ} {s : ℝ}

/-- The inverse on `Re γ = 1/2`, symmetrically truncated at height `T`, recovers `f s` at
a positive squared size `s` satisfying Dini's condition. -/
theorem tendsto_truncated_bfklMellinInv (hf : MellinConvergent f (-1 / 2))
    (hs : 0 < s) {δ : ℝ} (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f s) / ((t - s : ℝ) : ℂ))
      volume (s - δ) (s + δ)) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
      ∫ ν in -T..T, (s : ℂ) ^ (1 / 2 + ν * I) * bfklMellin f (1 / 2 + ν * I))
      atTop (𝓝 (f s)) := by
  have hf' : MellinConvergent f ((↑(-1 / 2 : ℝ)) : ℂ) := by exact_mod_cast hf
  refine (TauCeti.tendsto_truncated_mellinInv_of_dini hf' hs hδ hdini).congr fun T ↦ ?_
  congr 1
  let g (ν : ℝ) := (s : ℂ) ^ (1 / 2 + ν * I) * bfklMellin f (1 / 2 + ν * I)
  calc
    _ = ∫ ν in -T..T, g (-ν) := by
      apply intervalIntegral.integral_congr
      intro ν _
      have h : ((-1 / 2 : ℝ) : ℂ) + ν * I = -(1 / 2 + ((-ν : ℝ) : ℂ) * I) := by
        push_cast
        ring
      simp only [h, neg_neg, g, bfklMellin_eq_mellin]
    _ = ∫ ν in -T..T, g ν := by rw [intervalIntegral.integral_comp_neg, neg_neg]

/-- The Golec-Biernat-Wüsthoff profile has an absolutely convergent BFKL transform for
`0 < Re γ < 1`, including at zero saturation scale. -/
theorem mellinConvergent_golecBiernatWusthoff (Qs : ℝ) {γ : ℂ}
    (hγ : γ.re ∈ Ioo (0 : ℝ) 1) :
    MellinConvergent (fun t : ℝ ↦ ((1 - Real.exp (-(Qs ^ 2 / 4 * t)) : ℝ) : ℂ)) (-γ) := by
  let c : ℝ := Qs ^ 2 / 4
  let f (t : ℝ) : ℂ := ((1 - Real.exp (-(c * t)) : ℝ) : ℂ)
  have hc : 0 ≤ c := by positivity
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-(c * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc ht)))
  refine mellinConvergent_of_isBigO_rpow (f := f) (a := 0) (b := -1)
    (hf.continuousOn.locallyIntegrableOn measurableSet_Ioi) ?_
    (by simpa using hγ.1) ?_ (by simpa using hγ.2)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [f, norm_real, Real.norm_of_nonneg (hnonneg t ht), neg_zero, Real.rpow_zero,
      norm_one, one_mul]
    exact sub_le_self _ (Real.exp_pos _).le
  · refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h := Real.add_one_le_exp (-(c * t))
    simp only [f, norm_real, Real.norm_of_nonneg (hnonneg t ht.le), neg_neg,
      Real.rpow_one, Real.norm_of_nonneg ht.le]
    linarith

/-- At the centre of the contour the Golec-Biernat-Wüsthoff coefficient has strictly
positive real part for every nonzero saturation scale. -/
theorem bfklMellin_golecBiernatWusthoff_one_half_re_pos {Qs : ℝ} (hQs : Qs ≠ 0) :
    0 < (bfklMellin (fun t : ℝ ↦ ((1 - Real.exp (-(Qs ^ 2 / 4 * t)) : ℝ) : ℂ)) (1 / 2)).re := by
  let f (t : ℝ) : ℂ := ((1 - Real.exp (-(Qs ^ 2 / 4 * t)) : ℝ) : ℂ)
  let g (t : ℝ) : ℂ := (t : ℂ) ^ (-(1 / 2 : ℂ) - 1) * f t
  have hγ : (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using mellinConvergent_golecBiernatWusthoff Qs hγ
  have hpos (t : ℝ) (ht : 0 < t) : 0 < (g t).re := by
    have hexp : Real.exp (-(Qs ^ 2 / 4 * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
    have hpow : (t : ℂ) ^ (-(1 / 2 : ℂ) - 1) =
        ((t ^ (-(1 / 2 : ℝ) - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]
      push_cast
      rfl
    simp only [g, f, hpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (sub_pos.mpr hexp)
  rw [bfklMellin_def]
  have he : (∫ t in Ioi (0 : ℝ), (g t).re) = (∫ t in Ioi (0 : ℝ), g t).re := integral_re hg
  suffices 0 < ∫ t in Ioi (0 : ℝ), (g t).re from he ▸ this
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (g t).re :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hpos t ht).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hae hg.re).mpr ?_
  have hsupport : Function.support (fun t ↦ (g t).re) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne'
  rw [hsupport, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The inverse BFKL contour integral of the Golec-Biernat-Wüsthoff profile converges at
every pair of distinct transverse endpoints. -/
theorem tendsto_truncated_bfklMellinInv_golecBiernatWusthoff
    (Qs : ℝ) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) * ∫ ν in -T..T,
      ((‖x - y‖ ^ 2 : ℝ) : ℂ) ^ (1 / 2 + ν * I) *
        bfklMellin (fun t : ℝ ↦ ((1 - Real.exp (-(Qs ^ 2 / 4 * t)) : ℝ) : ℂ)) (1 / 2 + ν * I))
      atTop (𝓝 (golecBiernatWusthoff Qs x y : ℂ)) := by
  let f (t : ℝ) : ℂ := ((1 - Real.exp (-(Qs ^ 2 / 4 * t)) : ℝ) : ℂ)
  let s : ℝ := ‖x - y‖ ^ 2
  have hd : Differentiable ℝ f := by
    dsimp [f]
    fun_prop
  have hds : Continuous (dslope f s) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨hd.continuous.continuousOn, hd s⟩
  have hγ : (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [golecBiernatWusthoff_def]
  refine tendsto_truncated_bfklMellinInv
    (by simpa only [neg_div] using mellinConvergent_golecBiernatWusthoff Qs hγ)
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)) (δ := 1) one_ne_zero ?_
  refine (hds.intervalIntegrable (s - 1) (s + 1)).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with t ht
  rw [dslope_of_ne _ ht, slope_def_module, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

end EpsilonEridani.QFT.SmallX
