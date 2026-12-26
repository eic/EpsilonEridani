/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.Calculus.Deriv.Integrable
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Dini
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.Bochner.Set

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
inverse recover the profile at positive squared sizes satisfying Dini's condition, by TauCeti's
`tendsto_truncated_mellinInv_of_dini`. At a differentiability point, TauCeti's
`DifferentiableAt.exists_intervalIntegrable_inv_smul_sub` supplies the local integrability for
the profile extended by zero from the positive half-line.
TauCeti's compensated exponential integrability theorem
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
    bfklMellin (fun t ↦ f t + g t) γ = bfklMellin f γ + bfklMellin g γ := by
  simpa only [bfklMellin_eq_mellin] using (hasMellin_add hf hg).2

/-- A constant complex multiplier factors out of the BFKL Mellin transform. -/
theorem bfklMellin_const_mul (a : ℂ) :
    bfklMellin (fun t ↦ a * f t) γ = a * bfklMellin f γ := by
  simpa only [bfklMellin_eq_mellin, smul_eq_mul] using mellin_const_smul f (-γ) a

/-- The zero profile has zero BFKL Mellin transform. -/
@[simp] theorem bfklMellin_zero : bfklMellin (0 : ℝ → ℂ) γ = 0 := by
  simp [bfklMellin_eq_integral]

/-- Negating the profile negates its BFKL Mellin transform. -/
@[simp] theorem bfklMellin_neg : bfklMellin (-f) γ = -bfklMellin f γ := by
  simpa only [neg_one_mul, Pi.neg_def] using bfklMellin_const_mul (f := f) (γ := γ) (-1)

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

/-- If the forward transform converges absolutely on `Re γ = c`, the inverse on that line,
symmetrically truncated at height `T`, tends to `f s` as `T → ∞` at every positive squared
size `s` satisfying Dini's condition. -/
theorem tendsto_truncatedBfklMellinInv_of_dini {c : ℝ}
    (hf : MellinConvergent f (-(c : ℂ))) (hs : 0 < s) {δ : ℝ} (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f s) / ((t - s : ℝ) : ℂ))
      volume (s - δ) (s + δ)) :
    Tendsto (truncatedBfklMellinInv (bfklMellin f) c s) atTop (𝓝 (f s)) := by
  have hf' : MellinConvergent f ((-c : ℝ) : ℂ) := by simpa only [ofReal_neg] using hf
  refine (TauCeti.tendsto_truncated_mellinInv_of_dini hf' hs hδ hdini).congr fun T ↦ ?_
  rw [truncatedBfklMellinInv_def]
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

/-- If the forward transform converges absolutely on `Re γ = c`, its symmetrically truncated
inverse tends to `f s` at each positive squared size `s` where `f` is differentiable. -/
theorem tendsto_truncatedBfklMellinInv_of_differentiableAt {c : ℝ}
    (hf : MellinConvergent f (-(c : ℂ))) (hs : 0 < s) (hd : DifferentiableAt ℝ f s) :
    Tendsto (truncatedBfklMellinInv (bfklMellin f) c s) atTop (𝓝 (f s)) := by
  let f₀ := (Ioi (0 : ℝ)).indicator f
  -- The Mellin weight is nonzero on the half-line, so convergence gives measurability there.
  have hm : AEStronglyMeasurable f₀ volume := by
    apply (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2
    have hw : Measurable (fun t : ℝ ↦ (t : ℂ) ^ (-(c : ℂ) - 1)) := by fun_prop
    refine (aestronglyMeasurable_fun_smul_iff₀ hw.aestronglyMeasurable ?_).1 hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'))
  have heq : f₀ =ᶠ[𝓝 s] f := eqOn_indicator.eventuallyEq_of_mem (Ioi_mem_nhds hs)
  have htransform : bfklMellin f₀ = bfklMellin f := by
    funext γ
    rw [bfklMellin_eq_mellin f₀, bfklMellin_eq_integral f]
    simpa only [f₀, smul_eq_mul] using TauCeti.mellin_indicator_Ioi f le_rfl (-γ)
  have hf₀ : MellinConvergent f₀ (-(c : ℂ)) :=
    (TauCeti.mellinConvergent_indicator_Ioi_iff le_rfl).2 hf
  obtain ⟨δ, hδ, h⟩ := (heq.differentiableAt_iff.mpr hd).exists_intervalIntegrable_inv_smul_sub hm
  rw [← htransform, ← heq.eq_of_nhds]
  refine tendsto_truncatedBfklMellinInv_of_dini hf₀ hs hδ.ne' ?_
  -- The reflection `v = s - t` reverses the endpoints and negates the quotient.
  have h' := (h.comp_sub_left s).symm.neg
  rw [sub_neg_eq_add] at h'
  convert h' using 1
  funext t
  simp only [Pi.neg_apply, sub_sub_self, real_smul, ofReal_inv, div_eq_inv_mul, ← neg_mul]
  rw [← neg_sub s t, ofReal_neg, inv_neg]

/-- At a real exponent, the convergent transform of a real profile that is positive almost
everywhere on the positive half-line has strictly positive real part. -/
theorem bfklMellin_re_pos_of_ae_pos {u : ℝ → ℝ} {c : ℝ}
    (hu : MellinConvergent (fun t ↦ (u t : ℂ)) (-(c : ℂ)))
    (hpos : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < u t) :
    0 < (bfklMellin (fun t ↦ (u t : ℂ)) c).re := by
  have hcast (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (t : ℂ) ^ (-(c : ℂ) - 1) * (u t : ℂ) = ((t ^ (-c - 1) * u t : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow (mem_Ioi.mp ht).le, ofReal_sub, ofReal_neg, ofReal_one]
  have hk : IntegrableOn (fun t ↦ ((t ^ (-c - 1) * u t : ℝ) : ℂ)) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-(c : ℂ) - 1) * (u t : ℂ)) (Ioi 0) := by
      simpa only [MellinConvergent, smul_eq_mul] using hu
    exact h.congr_fun hcast measurableSet_Ioi
  have hreal : IntegrableOn (fun t ↦ t ^ (-c - 1) * u t) (Ioi 0) := by
    simpa only [IntegrableOn, reCLM_apply, ofReal_re] using reCLM.integrable_comp hk
  rw [bfklMellin_eq_integral, setIntegral_congr_fun measurableSet_Ioi hcast,
    integral_complex_ofReal, ofReal_re]
  refine TauCeti.setIntegral_pos_of_ae_pos (by simp) hreal ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hpos] with t ht hut
  exact mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _) hut

/-- The Golec-Biernat-Wüsthoff profile has an absolutely convergent BFKL transform for
`0 < Re γ < 1`, including at zero saturation scale. -/
theorem mellinConvergent_golecBiernatWusthoffProfile (Qs : ℝ) {γ : ℂ}
    (hγ : γ.re ∈ Ioo (0 : ℝ) 1) :
    MellinConvergent (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) (-γ) := by
  have hu : Continuous (fun t ↦ (golecBiernatWusthoffProfile Qs t : ℂ)) :=
    continuous_ofReal.comp (differentiable_golecBiernatWusthoffProfile Qs).continuous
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
  exact bfklMellin_re_pos_of_ae_pos
    (mellinConvergent_golecBiernatWusthoffProfile Qs (by simpa only [ofReal_re] using hc))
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
  let u (t : ℝ) := (golecBiernatWusthoffProfile Qs t : ℂ)
  have hd : Differentiable ℝ u :=
    differentiable_ofReal.comp (differentiable_golecBiernatWusthoffProfile Qs)
  rw [golecBiernatWusthoff_eq_profile]
  exact tendsto_truncatedBfklMellinInv_of_differentiableAt
    (mellinConvergent_golecBiernatWusthoffProfile Qs (by simpa only [ofReal_re] using hc))
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)) (hd _)

end EpsilonEridani.QFT.SmallX
