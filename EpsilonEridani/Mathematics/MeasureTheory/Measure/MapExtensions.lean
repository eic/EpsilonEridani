/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measure pushforwards

Support bounds for the reciprocal pushforward of a real measure.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- A measure concentrated on `[a, ∞)` for positive `a` pushes forward under reciprocation
to a measure concentrated on `(0, a⁻¹]`. -/
theorem ae_mem_Ioc_map_inv_of_ae_le {ν : Measure ℝ} {a : ℝ}
    (ha : 0 < a) (hν : ∀ᵐ ω ∂ν, a ≤ ω) :
    ∀ᵐ z ∂ν.map (fun ω : ℝ => ω⁻¹), z ∈ Set.Ioc 0 a⁻¹ :=
  (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioc).mpr <|
    hν.mono fun _ hω =>
      ⟨inv_pos.mpr (ha.trans_le hω), (inv_le_inv₀ (ha.trans_le hω) ha).mpr hω⟩

end EpsilonEridani
