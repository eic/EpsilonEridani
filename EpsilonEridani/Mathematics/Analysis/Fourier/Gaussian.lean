/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier transform of the self-dual Gaussian

The normalized Gaussian on the real line is fixed by the Fourier transform, giving an explicit
profile whose transform is again an integrable Gaussian.
-/

public section

namespace EpsilonEridani

open scoped FourierTransform

/-- The Gaussian `exp(-π z²)` is fixed by the Fourier transform on the real line. -/
theorem fourier_gaussian_pi_eq_self :
    𝓕 (fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2)) =
      fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2) := by
  simpa only [mul_one, Complex.one_cpow, div_one, one_mul] using
    fourier_gaussian_pi (b := 1) (by simp)

end EpsilonEridani
