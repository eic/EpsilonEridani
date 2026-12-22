/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrability of the conjugate reflection

## Main results

* `MeasureTheory.Integrable.of_eq_conj_neg`: under a negation-invariant measure, the complex
  conjugate of a reflected integrable function is integrable. This combines
  `MeasureTheory.Integrable.comp_neg` with the conjugation `RCLike.conjCLE`.
-/

public section

namespace MeasureTheory

open scoped ComplexConjugate

/-- Under a negation-invariant measure, a function that is the complex conjugate of an integrable
function reflected through the origin is integrable. -/
theorem Integrable.of_eq_conj_neg {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableNeg G] [RCLike 𝕜] {μ : Measure G} [μ.IsNegInvariant] {f g : G → 𝕜}
    (hf : Integrable f μ) (hg : ∀ s, g s = conj (f (-s))) : Integrable g μ := by
  rw [funext hg]
  exact (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp hf.comp_neg

end MeasureTheory
