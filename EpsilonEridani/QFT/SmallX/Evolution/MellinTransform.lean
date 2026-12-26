/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Dini
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Mellin inversion for the forward BFKL sector

An impact-parameter-independent, azimuthally symmetric dipole amplitude has a profile `f` in
the squared size `s = ‖x - y‖²`. A mode in coordinate space has size dependence `s ^ γ`,
so its spectral coefficient is computed with `s ^ (-γ) ds / s`. This is Mathlib's
`mellin f (-γ)`. Inversion on the line `γ = c + iν` uses the measure `dν / (2π)`, with
`c = 1/2` for the central BFKL contour.

When the forward transform converges absolutely on that line, symmetric truncations of the
inverse recover the profile at positive squared sizes satisfying Dini's condition, by TauCeti's
`tendsto_truncated_mellinInv_of_dini`. TauCeti's compensated exponential integrability theorem
gives absolute convergence for the Golec-Biernat-Wüsthoff profile throughout `0 < Re γ < 1`.
At nonzero saturation scale its coefficient has positive real part for real exponents in
that strip, including `γ = 1/2`.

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
theorem bfklMellin_eq_integral (f : ℝ → ℂ) (γ : ℂ) :
    bfklMellin f γ = ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-γ - 1) * f s := by
  simp only [bfklMellin_eq_mellin, mellin, smul_eq_mul]

variable {f g : ℝ → ℂ} {s : ℝ} {γ : ℂ}

/-- The BFKL Mellin transform is additive at exponents where both transforms converge. -/
theorem bfklMellin_add (hf : MellinConvergent f (-γ)) (hg : MellinConvergent g (-γ)) :
    bfklMellin (fun t ↦ f t + g t) γ = bfklMellin f γ + bfklMellin g γ :=
  (hasMellin_add hf hg).2

/-- A constant complex multiplier factors out of the BFKL Mellin transform. -/
theorem bfklMellin_const_mul (a : ℂ) :
    bfklMellin (fun t ↦ a * f t) γ = a * bfklMellin f γ := by
  simpa only [bfklMellin_eq_mellin, smul_eq_mul] using mellin_const_smul f (-γ) a

/-- Rescaling squared size by a positive factor `a` multiplies the transform by `a ^ γ`. -/
theorem bfklMellin_comp_mul_left {a : ℝ} (ha : 0 < a) :
    bfklMellin (fun t ↦ f (a * t)) γ = (a : ℂ) ^ γ * bfklMellin f γ := by
  simpa only [bfklMellin_eq_mellin, neg_neg, smul_eq_mul] using mellin_comp_mul_left f (-γ) ha

/-- If the forward transform converges absolutely on `Re γ = c`, the inverse on that line,
symmetrically truncated at height `T`, tends to `f s` as `T → ∞` at every positive squared
size `s` satisfying Dini's condition. -/
theorem tendsto_truncated_bfklMellinInv_of_dini {c : ℝ}
    (hf : MellinConvergent f (-(c : ℂ))) (hs : 0 < s) {δ : ℝ} (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f s) / ((t - s : ℝ) : ℂ))
      volume (s - δ) (s + δ)) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
      ∫ ν in -T..T, (s : ℂ) ^ (c + ν * I) * bfklMellin f (c + ν * I))
      atTop (𝓝 (f s)) := by
  have hf' : MellinConvergent f ((-c : ℝ) : ℂ) := by simpa only [ofReal_neg] using hf
  refine (TauCeti.tendsto_truncated_mellinInv_of_dini hf' hs hδ hdini).congr fun T ↦ ?_
  congr 1
  let k (ν : ℝ) := (s : ℂ) ^ (c + ν * I) * bfklMellin f (c + ν * I)
  calc
    _ = ∫ ν in -T..T, k (-ν) := by
      apply intervalIntegral.integral_congr
      intro ν _
      have h : ((-c : ℝ) : ℂ) + ν * I = -((c : ℂ) + ((-ν : ℝ) : ℂ) * I) := by
        simp only [ofReal_neg, neg_mul, neg_add, neg_neg]
      simp only [h, neg_neg, k, bfklMellin_eq_mellin]
    _ = ∫ ν in -T..T, k ν := by rw [intervalIntegral.integral_comp_neg, neg_neg]

/-- At a real exponent, the convergent transform of a strictly positive real profile has
strictly positive real part. -/
theorem bfklMellin_re_pos_of_pos {u : ℝ → ℝ} {c : ℝ}
    (hu : MellinConvergent (fun t ↦ (u t : ℂ)) (-(c : ℂ)))
    (hpos : ∀ t > 0, 0 < u t) :
    0 < (bfklMellin (fun t ↦ (u t : ℂ)) c).re := by
  let k (t : ℝ) := (t : ℂ) ^ (-(c : ℂ) - 1) * (u t : ℂ)
  have hk : IntegrableOn k (Ioi 0) := by simpa only [MellinConvergent, smul_eq_mul] using hu
  rw [bfklMellin_eq_integral]
  change 0 < (∫ t in Ioi (0 : ℝ), k t).re
  have hre : (∫ t in Ioi (0 : ℝ), (k t).re) = (∫ t in Ioi (0 : ℝ), k t).re := integral_re hk
  rw [← hre]
  refine TauCeti.setIntegral_pos_of_ae_pos (by simp) hk.re
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have ht' : 0 < t := ht
  change 0 < (k t).re
  simp only [k, ← ofReal_neg, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow ht'.le,
    ← ofReal_mul, ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos ht' _) (hpos t ht')

/-- The Golec-Biernat-Wüsthoff profile has an absolutely convergent BFKL transform for
`0 < Re γ < 1`, including at zero saturation scale. -/
theorem mellinConvergent_golecBiernatWusthoff (Qs : ℝ) {γ : ℂ}
    (hγ : γ.re ∈ Ioo (0 : ℝ) 1) :
    MellinConvergent (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) (-γ) := by
  let u (t : ℝ) := (golecBiernatWusthoffProfile Qs t : ℂ)
  have hu : Continuous u := by
    simp only [u, golecBiernatWusthoffProfile_def]
    fun_prop
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
    hu.aestronglyMeasurable]
  have h := TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow
    (p := 1) (s := Qs ^ 2 / 4) (by positivity) hγ.1 hγ.2
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hnonneg : 0 ≤ 1 - Real.exp (-(Qs ^ 2 / 4 * t)) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hexponent : (-γ).re - 1 = -(γ.re + 1) := by
    rw [neg_re]
    ring
  simp only [u, golecBiernatWusthoffProfile_def, norm_real, Real.norm_of_nonneg hnonneg,
    Real.rpow_one, hexponent]

/-- At any real exponent in the fundamental strip, the Golec-Biernat-Wüsthoff coefficient
has strictly positive real part for every nonzero saturation scale. -/
theorem bfklMellin_golecBiernatWusthoff_re_pos {Qs c : ℝ} (hQs : Qs ≠ 0)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < (bfklMellin (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) c).re := by
  refine bfklMellin_re_pos_of_pos
    (mellinConvergent_golecBiernatWusthoff Qs (by simpa only [ofReal_re] using hc)) ?_
  intro t ht
  rw [golecBiernatWusthoffProfile_def, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

/-- At distinct transverse endpoints, symmetric truncations of the inverse BFKL contour
integral of the Golec-Biernat-Wüsthoff profile on `Re γ = c` tend to
`golecBiernatWusthoff Qs x y` as the truncation height tends to infinity, for `0 < c < 1`. -/
theorem tendsto_truncated_bfklMellinInv_golecBiernatWusthoff
    (Qs : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) * ∫ ν in -T..T,
      ((‖x - y‖ ^ 2 : ℝ) : ℂ) ^ (c + ν * I) *
        bfklMellin (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) (c + ν * I))
      atTop (𝓝 (golecBiernatWusthoff Qs x y : ℂ)) := by
  let u (t : ℝ) := (golecBiernatWusthoffProfile Qs t : ℂ)
  have hd : Differentiable ℝ u := by
    simp only [u, golecBiernatWusthoffProfile_def]
    fun_prop
  rw [golecBiernatWusthoff_eq_profile]
  refine tendsto_truncated_bfklMellinInv_of_dini
    (mellinConvergent_golecBiernatWusthoff Qs (by simpa only [ofReal_re] using hc))
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)) (δ := 1) one_ne_zero ?_
  exact intervalIntegrable_sub_div_sub_of_differentiableAt hd.continuous (hd _) _ _

end EpsilonEridani.QFT.SmallX
