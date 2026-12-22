/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Fourier.Continuous

/-!
# Parity of Fourier transforms

Reflection commutes with the Fourier transform on a real inner product space, so even and odd
functions have even and odd Fourier transforms, respectively.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier transform of a reflected function is the reflected Fourier transform. -/
theorem fourier_apply_neg (f : V → E) (x : V) :
    𝓕 f (-x) = 𝓕 (fun y => f (-y)) x := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]

/-- The Fourier transform preserves evenness. -/
theorem _root_.Function.Even.fourier {f : V → E} (hf : Function.Even f) : Function.Even (𝓕 f) := by
  intro x
  rw [fourier_apply_neg, show (fun y => f (-y)) = f from funext hf]

/-- The Fourier transform preserves oddness. -/
theorem _root_.Function.Odd.fourier {f : V → E} (hf : Function.Odd f) : Function.Odd (𝓕 f) := by
  intro x
  rw [fourier_apply_neg, show (fun y => f (-y)) = -f from funext hf, Real.fourier_neg, Pi.neg_apply]

end EpsilonEridani
