/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-everywhere statements from a family of measure-preserving maps

To prove that a measurable property holds almost everywhere it is enough to move every point by a
family of measure-preserving maps `T φ` and to show that, for almost every point, the moved point
has the property for almost every parameter `φ`. This is Fubini's theorem on the product of the
space with the parameter space.
-/

public section

open Filter

namespace MeasureTheory

/-- If every `T φ` preserves `μ` and, for almost every `x`, the property `P` holds at `T φ x` for
almost every parameter `φ`, then `P` holds almost everywhere. -/
theorem ae_of_ae_ae_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {ν : Measure β} [SFinite ν] [NeZero ν] {T : β → α → α}
    (hT : Measurable fun x : α × β => T x.2 x.1) (hμ : ∀ φ, MeasurePreserving (T φ) μ μ)
    {P : α → Prop} (hP : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂μ, ∀ᵐ φ ∂ν, P (T φ x)) :
    ∀ᵐ x ∂μ, P x := by
  obtain ⟨φ, hφ⟩ := ((Measure.ae_ae_comm (p := fun x φ => P (T φ x)) (hT hP)).1 h).exists
  rw [← (hμ φ).map_eq]
  exact (ae_map_iff (hμ φ).aemeasurable hP).2 hφ

end MeasureTheory
