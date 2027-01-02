/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Inversion invariance of product measures

The product of two measures invariant under inversion (negation) is invariant under inversion
(negation) of the product group, provided the second measure is s-finite.

## Main results

* `MeasureTheory.Measure.prod.instIsInvInvariant`, `MeasureTheory.Measure.prod.instIsNegInvariant`:
  the product of inversion-invariant (negation-invariant) measures, the second s-finite, is
  inversion-invariant (negation-invariant).
* `MeasureTheory.Measure.prod.instIsInvInvariantVolume`,
  `MeasureTheory.Measure.prod.instIsNegInvariantVolume`: the same for the product measure `volume`
  on a product of measure spaces.
-/

public section

namespace MeasureTheory.Measure

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H] [Inv G] [Inv H] [MeasurableInv G]
  [MeasurableInv H] (μ : Measure G) (ν : Measure H) [SFinite ν]

/-- The product of inversion-invariant measures, the second s-finite, is inversion-invariant. -/
@[to_additive /-- The product of negation-invariant measures, the second s-finite, is
negation-invariant. -/]
instance prod.instIsInvInvariant [μ.IsInvInvariant] [ν.IsInvInvariant] :
    (μ.prod ν).IsInvInvariant := by
  constructor
  -- Inversion on `G × H` is `Prod.map Inv.inv Inv.inv`, the form `map_prod_map` is stated in;
  -- `rw` cannot match it through the `Measure.inv` wrapper of the goal.
  change map (Prod.map Inv.inv Inv.inv) (μ.prod ν) = μ.prod ν
  rw [← map_prod_map μ ν measurable_inv measurable_inv, map_inv_eq_self μ, map_inv_eq_self ν]

/-- The product measure `volume` on a product of measure spaces with inversion-invariant
`volume`s, the second s-finite, is inversion-invariant. -/
@[to_additive /-- The product measure `volume` on a product of measure spaces with
negation-invariant `volume`s, the second s-finite, is negation-invariant. -/]
instance prod.instIsInvInvariantVolume {G H : Type*} [MeasureSpace G] [MeasureSpace H] [Inv G]
    [Inv H] [MeasurableInv G] [MeasurableInv H] [SFinite (volume : Measure H)]
    [(volume : Measure G).IsInvInvariant]
    [(volume : Measure H).IsInvInvariant] : (volume : Measure (G × H)).IsInvInvariant :=
  prod.instIsInvInvariant _ _

end MeasureTheory.Measure
