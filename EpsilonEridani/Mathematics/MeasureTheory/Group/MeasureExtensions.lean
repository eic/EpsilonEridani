/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Inversion of measures

`ae_mem_Ioc_map_inv_of_ae_one_le` shows that reciprocation takes measures concentrated
on `[1, ∞)` to measures concentrated on `(0, 1]`. TauCeti provides the inversion and
negation invariance instances for product measures.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- The reciprocal pushforward of a measure concentrated on `[1, ∞)` lies almost everywhere
in `(0, 1]`. -/
theorem ae_mem_Ioc_map_inv_of_ae_one_le {ν : Measure ℝ}
    (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ∀ᵐ z ∂ν.map (fun ω : ℝ => ω⁻¹), z ∈ Set.Ioc (0 : ℝ) 1 :=
  (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioc).mpr <|
    hν.mono fun ω hω => one_le_inv_iff₀.mp (by simpa using hω : 1 ≤ (ω⁻¹)⁻¹)

end EpsilonEridani
