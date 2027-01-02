/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrals of indicators

An indicator cutoff contained in `(a, b]` turns an interval integral into a set integral over
the cutoff.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- An interval integral of an indicator of a null measurable subset of `(a, b]` equals the
set integral over that subset. -/
theorem intervalIntegral_indicator_of_subset_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → E}
    (hs : NullMeasurableSet s μ) (hsub : s ⊆ Set.Ioc a b) :
    (∫ x in a..b, s.indicator f x ∂μ) = ∫ x in s, f x ∂μ := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    (Set.support_indicator_subset.trans hsub), integral_indicator₀ hs]

end EpsilonEridani
