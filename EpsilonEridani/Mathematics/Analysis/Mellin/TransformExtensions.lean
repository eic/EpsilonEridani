/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.MellinTransform
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Positivity of the Mellin transform

At a real exponent where the Mellin transform converges absolutely, a real profile that is
positive almost everywhere on the positive half-line gives a coefficient with positive real part.
-/

public section

open Complex MeasureTheory Set

namespace EpsilonEridani

/-- At a real exponent, the convergent transform of a real profile that is positive almost
everywhere on the positive half-line has strictly positive real part. -/
theorem _root_.MellinConvergent.mellin_re_pos_of_ae_pos {u : ℝ → ℝ} {σ : ℝ}
    (hu : MellinConvergent (fun t ↦ (u t : ℂ)) (σ : ℂ))
    (hpos : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < u t) :
    0 < (mellin (fun t ↦ (u t : ℂ)) (σ : ℂ)).re := by
  have hcast (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (t : ℂ) ^ ((σ : ℂ) - 1) * (u t : ℂ) = ((t ^ (σ - 1) * u t : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow (mem_Ioi.mp ht).le, ofReal_sub, ofReal_one]
  have hk : IntegrableOn (fun t ↦ ((t ^ (σ - 1) * u t : ℝ) : ℂ)) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) * (u t : ℂ)) (Ioi 0) := by
      simpa only [MellinConvergent, smul_eq_mul] using hu
    exact h.congr_fun hcast measurableSet_Ioi
  have hreal : IntegrableOn (fun t ↦ t ^ (σ - 1) * u t) (Ioi 0) := by
    simpa only [IntegrableOn, reCLM_apply, ofReal_re] using reCLM.integrable_comp hk
  simp only [mellin, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcast, integral_complex_ofReal, ofReal_re]
  refine TauCeti.setIntegral_pos_of_ae_pos (by simp) hreal ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hpos] with t ht hut
  exact mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _) hut

end EpsilonEridani
