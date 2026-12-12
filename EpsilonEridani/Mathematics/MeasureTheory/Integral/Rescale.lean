/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Linear rescaling of a set integral over a closed interval

* `integral_comp_mul_left_Icc`: for `0 < u`,
  `∫_{[a,b]} F (u v) dv = u⁻¹ • ∫_{[u a, u b]} F y dy`, the closed-interval companion of
  Mathlib's `MeasureTheory.integral_comp_mul_left_Ioi`.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set

/-- **Linear rescaling of a set integral over a closed interval**: for `0 < u`,
`∫_{[a,b]} F (u v) dv = u⁻¹ • ∫_{[u a, u b]} F y dy`. This is the `[a, b]` case of Mathlib's
`MeasureTheory.Measure.setIntegral_comp_smul_of_pos`, stated like
`MeasureTheory.integral_comp_mul_left_Ioi`. -/
theorem integral_comp_mul_left_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    ∫ v in Icc a b, F (u * v) = u⁻¹ • ∫ y in Icc (u * a) (u * b), F y := by
  have h := Measure.setIntegral_comp_smul_of_pos volume F (Icc a b) hu
  simpa only [smul_eq_mul, Module.finrank_self, pow_one,
    LinearOrderedField.smul_Icc hu] using h

end EpsilonEridani
