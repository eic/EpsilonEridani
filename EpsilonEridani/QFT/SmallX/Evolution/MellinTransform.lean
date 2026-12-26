/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
public import Mathlib.Analysis.MellinTransform
import EpsilonEridani.Mathematics.Analysis.Mellin.InversionExtensions
import EpsilonEridani.Mathematics.Analysis.Mellin.TransformExtensions
import TauCeti.Analysis.MellinTransform.Dini
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower

/-!
# Mellin inversion for the forward BFKL sector

An impact-parameter-independent, azimuthally symmetric dipole amplitude has a profile `f` in
the squared size `s = ‖x - y‖²`. Its modes have size dependence `s ^ γ`, as in
`EpsilonEridani.QFT.SmallX.Evolution.CharacteristicFunction`. The rescaled profile
`f(s) / s` has modes `s ^ (γ - 1)` with the same spectral coefficients: its analysis weight
`s ^ (1 - γ) ds / s` gives the analysis weight `s ^ (-γ) ds / s` on `f`. The resulting
coefficient is Mathlib's `mellin f (-γ)`. The truncated inverse `truncatedBfklMellinInv` on
the line `γ = c + iν` uses the measure `dν / (2π)`, with `c = 1/2` for the central BFKL contour.

When the forward transform converges absolutely on that line, symmetric truncations of the
inverse recover the profile at positive squared sizes satisfying Dini's condition
(`tendsto_truncatedBfklMellinInv_of_dini`) or where the profile is differentiable
(`tendsto_truncatedBfklMellinInv_of_differentiableAt`). The Dini result uses
`TauCeti.tendsto_truncated_mellinInv_of_dini`.

The Golec-Biernat-Wüsthoff profile has an absolutely convergent transform throughout
`0 < Re γ < 1`. For `0 < c < 1` the truncated inverses recover `golecBiernatWusthoff Qs x y`
at distinct endpoints (`tendsto_truncatedBfklMellinInv_golecBiernatWusthoff`). At nonzero
saturation scale its coefficient has positive real part for real exponents in that strip,
including `γ = 1/2`.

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
    bfklMellin (fun t ↦ f t + g t) γ = bfklMellin f γ + bfklMellin g γ := by
  simpa only [bfklMellin_eq_mellin] using (hasMellin_add hf hg).2

/-- The BFKL Mellin transform preserves subtraction where both transforms converge. -/
theorem bfklMellin_sub (hf : MellinConvergent f (-γ)) (hg : MellinConvergent g (-γ)) :
    bfklMellin (fun t ↦ f t - g t) γ = bfklMellin f γ - bfklMellin g γ := by
  simpa only [bfklMellin_eq_mellin] using (hasMellin_sub hf hg).2

/-- A constant complex multiplier factors out of the BFKL Mellin transform. -/
theorem bfklMellin_const_mul (a : ℂ) :
    bfklMellin (fun t ↦ a * f t) γ = a * bfklMellin f γ := by
  simpa only [bfklMellin_eq_mellin, smul_eq_mul] using mellin_const_smul f (-γ) a

/-- The zero profile has zero BFKL Mellin transform. -/
@[simp] theorem bfklMellin_zero : bfklMellin (fun _ ↦ 0) γ = 0 := by
  simp [bfklMellin_eq_integral]

/-- Negating the profile negates its BFKL Mellin transform. -/
@[simp] theorem bfklMellin_neg : bfklMellin (fun t ↦ -f t) γ = -bfklMellin f γ := by
  simpa only [neg_one_mul] using bfklMellin_const_mul (f := f) (γ := γ) (-1)

/-- Rescaling squared size by a positive factor `a` multiplies the transform by `a ^ γ`. -/
theorem bfklMellin_comp_mul_left {a : ℝ} (ha : 0 < a) :
    bfklMellin (fun t ↦ f (a * t)) γ = (a : ℂ) ^ γ * bfklMellin f γ := by
  simpa only [bfklMellin_eq_mellin, neg_neg, smul_eq_mul] using mellin_comp_mul_left f (-γ) ha

/-- The inverse BFKL contour integral of spectral data `F` at squared size `s`, along
`Re γ = c` and symmetrically truncated at height `T`. -/
noncomputable def truncatedBfklMellinInv (F : ℂ → ℂ) (c s T : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ ν in -T..T, (s : ℂ) ^ (c + ν * I) * F (c + ν * I)

/-- The truncated inverse uses the kernel `s ^ γ` and the measure `dν / (2π)`. -/
theorem truncatedBfklMellinInv_def (F : ℂ → ℂ) (c s T : ℝ) :
    truncatedBfklMellinInv F c s T =
      (1 / (2 * π) : ℂ) * ∫ ν in -T..T, (s : ℂ) ^ (c + ν * I) * F (c + ν * I) := (rfl)

/-- The truncated inverse of zero spectral data vanishes. -/
@[simp] theorem truncatedBfklMellinInv_zero (c s T : ℝ) :
    truncatedBfklMellinInv (fun _ ↦ 0) c s T = 0 := by
  simp [truncatedBfklMellinInv_def]

/-- A constant complex multiplier factors out of the truncated BFKL inverse. -/
theorem truncatedBfklMellinInv_const_mul (a : ℂ) (F : ℂ → ℂ) (c s T : ℝ) :
    truncatedBfklMellinInv (fun γ ↦ a * F γ) c s T = a * truncatedBfklMellinInv F c s T := by
  simp only [truncatedBfklMellinInv_def, mul_left_comm _ a, intervalIntegral.integral_const_mul]

/-- The truncated BFKL inverse is additive when both weighted contour integrands are
interval integrable. -/
theorem truncatedBfklMellinInv_add {F G : ℂ → ℂ} {c s T : ℝ}
    (hF : IntervalIntegrable (fun ν : ℝ ↦ (s : ℂ) ^ (c + ν * I) * F (c + ν * I)) volume (-T) T)
    (hG : IntervalIntegrable (fun ν : ℝ ↦ (s : ℂ) ^ (c + ν * I) * G (c + ν * I)) volume (-T) T) :
    truncatedBfklMellinInv (fun γ ↦ F γ + G γ) c s T =
      truncatedBfklMellinInv F c s T + truncatedBfklMellinInv G c s T := by
  simp only [truncatedBfklMellinInv_def, mul_add, intervalIntegral.integral_add hF hG]

/-- Symmetric truncation allows reflection from the BFKL contour to the Mellin contour
on `Re z = -c`. -/
private theorem truncatedBfklMellinInv_bfklMellin_eq (f : ℝ → ℂ) (c s T : ℝ) :
    truncatedBfklMellinInv (bfklMellin f) c s T =
      (1 / (2 * π) : ℂ) * ∫ ν in -T..T,
        (s : ℂ) ^ (-(((-c : ℝ) : ℂ) + ν * I)) * mellin f (((-c : ℝ) : ℂ) + ν * I) := by
  rw [truncatedBfklMellinInv_def]
  congr 1
  let k (ν : ℝ) := (s : ℂ) ^ (c + ν * I) * bfklMellin f (c + ν * I)
  calc
    (∫ ν in -T..T, k ν) = ∫ ν in -T..T, k (-ν) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro ν _
      simp only [k, bfklMellin_eq_mellin, ofReal_neg, neg_mul, neg_add, neg_neg]

/-- If the forward transform converges absolutely on `Re γ = c`, the inverse on that line,
symmetrically truncated at height `T`, tends to `f s` as `T → ∞` at every positive squared
size `s` satisfying Dini's condition. -/
theorem tendsto_truncatedBfklMellinInv_of_dini {c : ℝ}
    (hf : MellinConvergent f (-(c : ℂ))) (hs : 0 < s) {δ : ℝ} (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f s) / ((t - s : ℝ) : ℂ))
      volume (s - δ) (s + δ)) :
    Tendsto (truncatedBfklMellinInv (bfklMellin f) c s) atTop (𝓝 (f s)) := by
  have hf' : MellinConvergent f ((-c : ℝ) : ℂ) := by simpa only [ofReal_neg] using hf
  exact (TauCeti.tendsto_truncated_mellinInv_of_dini hf' hs hδ hdini).congr
    fun T ↦ (truncatedBfklMellinInv_bfklMellin_eq f c s T).symm

/-- If the forward transform converges absolutely on `Re γ = c`, its symmetrically truncated
inverse tends to `f s` at each positive squared size `s` where `f` is differentiable. -/
theorem tendsto_truncatedBfklMellinInv_of_differentiableAt {c : ℝ}
    (hf : MellinConvergent f (-(c : ℂ))) (hs : 0 < s) (hd : DifferentiableAt ℝ f s) :
    Tendsto (truncatedBfklMellinInv (bfklMellin f) c s) atTop (𝓝 (f s)) := by
  have hf' : MellinConvergent f ((-c : ℝ) : ℂ) := by simpa only [ofReal_neg] using hf
  exact (hf'.tendsto_truncated_mellinInv_of_differentiableAt hs hd).congr
    fun T ↦ (truncatedBfklMellinInv_bfklMellin_eq f c s T).symm

/-- The Golec-Biernat-Wüsthoff profile has an absolutely convergent BFKL transform for
`0 < Re γ < 1`, including at zero saturation scale. -/
theorem mellinConvergent_golecBiernatWusthoffProfile (Qs : ℝ) {γ : ℂ}
    (hγ : γ.re ∈ Ioo (0 : ℝ) 1) :
    MellinConvergent (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) (-γ) := by
  have hu : Continuous (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) := by fun_prop
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
    hu.aestronglyMeasurable]
  have h : IntegrableOn (fun t ↦ t ^ (-(γ.re + 1)) * golecBiernatWusthoffProfile Qs t)
      (Ioi 0) := by
    simpa only [Real.rpow_one, golecBiernatWusthoffProfile_def] using
      TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow
        (p := 1) (s := Qs ^ 2 / 4) (by positivity) hγ.1 hγ.2
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have hnonneg := golecBiernatWusthoffProfile_nonneg Qs (mem_Ioi.mp ht).le
  have hexponent : (-γ).re - 1 = -(γ.re + 1) := by
    rw [neg_re]
    ring
  simp only [norm_real, Real.norm_of_nonneg hnonneg, hexponent]

/-- At any real exponent in the fundamental strip, the Golec-Biernat-Wüsthoff coefficient
has strictly positive real part for every nonzero saturation scale. -/
theorem bfklMellin_golecBiernatWusthoffProfile_re_pos {Qs c : ℝ} (hQs : Qs ≠ 0)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < (bfklMellin (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) c).re := by
  rw [bfklMellin_eq_mellin, ← ofReal_neg]
  have hu := mellinConvergent_golecBiernatWusthoffProfile Qs (γ := (c : ℂ))
    (by simpa only [ofReal_re] using hc)
  exact MellinConvergent.mellin_re_pos_of_ae_pos (by simpa only [ofReal_neg] using hu)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ golecBiernatWusthoffProfile_pos hQs ht)

/-- At distinct transverse endpoints, symmetric truncations of the inverse BFKL contour
integral of the Golec-Biernat-Wüsthoff profile on `Re γ = c` tend to
`golecBiernatWusthoff Qs x y` as the truncation height tends to infinity, for `0 < c < 1`. -/
theorem tendsto_truncatedBfklMellinInv_golecBiernatWusthoff
    (Qs : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Tendsto (truncatedBfklMellinInv
      (bfklMellin (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ))) c (‖x - y‖ ^ 2))
      atTop (𝓝 (golecBiernatWusthoff Qs x y : ℂ)) := by
  rw [golecBiernatWusthoff_eq_profile]
  exact tendsto_truncatedBfklMellinInv_of_differentiableAt
    (mellinConvergent_golecBiernatWusthoffProfile Qs (by simpa only [ofReal_re] using hc))
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)) (by fun_prop)

end EpsilonEridani.QFT.SmallX
