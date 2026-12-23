/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Integral identities

* `integral_mul_conj_neg`: conjugating and reflecting a factor in a product integral
  gives the conjugated integral with the other factor reflected and conjugated, under a
  negation-invariant measure.
-/

@[expose] public section

namespace EpsilonEridani

open MeasureTheory
open scoped ComplexConjugate

/-- Under a negation-invariant measure, conjugating and reflecting one factor in a product
integral gives the conjugate of the integral with the other factor reflected and conjugated. -/
theorem integral_mul_conj_neg {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableNeg G]
    [RCLike 𝕜] {μ : Measure G} [μ.IsNegInvariant] {f g g' : G → 𝕜}
    (hg : ∀ s, g (-s) = conj (g' s)) :
    (∫ s, g s * conj (f (-s)) ∂μ) = conj (∫ s, g' s * f s ∂μ) := by
  rw [← integral_neg_eq_self (fun s => g s * conj (f (-s))) μ, ← integral_conj]
  simp only [hg, neg_neg, map_mul]

end EpsilonEridani
