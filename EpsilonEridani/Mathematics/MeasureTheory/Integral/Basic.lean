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

* `integral_sq_eq_zero_iff`: a real function whose square is integrable has `∫ f ^ 2 = 0`
  exactly when it vanishes almost everywhere. So a channel weight `∫ u ^ 2` of a wave function,
  or a profile overlap `∫ G ^ 2`, vanishes only for a null function.
* `integral_mul_conj_neg`: conjugating and reflecting a factor in a product integral
  gives the conjugated integral with the other factor reflected and conjugated, under a
  negation-invariant measure.
* `integrable_of_eq_conj_neg`: under a negation-invariant measure, the conjugate of a reflected
  integrable function is integrable.
-/

@[expose] public section

namespace EpsilonEridani

open MeasureTheory
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A real function with integrable square has vanishing integral of its square exactly when it
vanishes almost everywhere. -/
theorem integral_sq_eq_zero_iff {f : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, f x ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h] with x hx <;> simpa using hx

/-- Under a negation-invariant measure, conjugating and reflecting one factor in a product
integral gives the conjugate of the integral with the other factor reflected and conjugated. -/
theorem integral_mul_conj_neg {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableNeg G]
    [RCLike 𝕜] {μ : Measure G} [μ.IsNegInvariant] {f g g' : G → 𝕜}
    (hg : ∀ s, g (-s) = conj (g' s)) :
    (∫ s, g s * conj (f (-s)) ∂μ) = conj (∫ s, g' s * f s ∂μ) := by
  rw [← integral_neg_eq_self (fun s => g s * conj (f (-s))) μ, ← integral_conj]
  simp only [hg, neg_neg, map_mul]

/-- Under a negation-invariant measure, a function that is the complex conjugate of an integrable
function reflected through the origin is integrable. -/
theorem integrable_of_eq_conj_neg {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableNeg G] [RCLike 𝕜] {μ : Measure G} [μ.IsNegInvariant] {f g : G → 𝕜}
    (hf : Integrable f μ) (hg : ∀ s, g s = conj (f (-s))) : Integrable g μ := by
  rw [funext hg]
  exact (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp hf.comp_neg

end EpsilonEridani
