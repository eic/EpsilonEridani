/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import TauCeti.MeasureTheory.Integral.NormRpow
import EpsilonEridani.Mathematics.Analysis.ConvolutionExtensions
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrability of powers on an interval, and of `|u - v| ^ s` on a rectangle

For `-1 < s` the powers `x ^ s`, `|u - x| ^ s` and `(b - x) ^ s` are integrable on `[a, b]`; the
power `|t| ^ s` is integrable on bounded sets (`TauCeti.integrableOn_norm_sub_rpow_of_isBounded`).
Through the difference `u - v` (`MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc`), this
gives the integrability of the diagonal singularity `|u - v| ^ s` on a rectangle, which is the
singularity of the difference quotient of a Hölder function of exponent `s + 1`.

## Main statements

* `integrableOn_rpow_Icc`, `integrableOn_abs_sub_rpow_Icc`, `integrableOn_sub_rpow_Icc`: the powers
  `x ^ s`, `|u - x| ^ s` and `(b - x) ^ s` are integrable on `[a, b]` for `-1 < s`.
* `integrable_abs_sub_rpow_prod_Icc`: `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
  `[a, b] × [c, d]` for `-1 < s`.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

/-- `x ↦ x ^ s` is integrable on `[a, b]` for `-1 < s`: the `IntegrableOn` form of
`intervalIntegral.intervalIntegrable_rpow'`. -/
theorem integrableOn_rpow_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ s) (Icc a b) :=
  ((intervalIntegrable_iff' (by simp)).1 (intervalIntegral.intervalIntegrable_rpow' hs)).mono_set
    Icc_subset_uIcc

/-- The singularity `v ↦ |u - v| ^ s` is integrable on `[a, b]` for `-1 < s`. -/
theorem integrableOn_abs_sub_rpow_Icc {s : ℝ} (hs : -1 < s) (u a b : ℝ) :
    IntegrableOn (fun v : ℝ => |u - v| ^ s) (Icc a b) := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.integrableOn_norm_sub_rpow_of_isBounded (E := ℝ) (mu := volume) (by simpa using hs)
      (Metric.isBounded_Icc a b) u

/-- `x ↦ (b - x) ^ s` is integrable on `[a, b]` for `-1 < s`: the `IntegrableOn` form of
`TauCeti.intervalIntegrable_sub_rpow`. -/
theorem integrableOn_sub_rpow_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (fun x : ℝ => (b - x) ^ s) (Icc a b) :=
  ((intervalIntegrable_iff' (by simp)).1 (TauCeti.intervalIntegrable_sub_rpow hs a b)).mono_set
    Icc_subset_uIcc

/-- The diagonal singularity `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
`[a, b] × [c, d]` for `-1 < s`. -/
theorem integrable_abs_sub_rpow_prod_Icc {s : ℝ} (hs : -1 < s) (a b c d : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  simpa only [zero_sub, abs_neg] using
    (integrableOn_abs_sub_rpow_Icc hs 0 (a - d) (b - c)).integrable_comp_sub_prod_Icc

end EpsilonEridani
