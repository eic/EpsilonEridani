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
(negation) of the product group.

## Main results

* `MeasureTheory.Measure.prod.instIsInvInvariant`, `MeasureTheory.Measure.prod.instIsNegInvariant`:
  the product of inversion-invariant (negation-invariant) s-finite measures is
  inversion-invariant (negation-invariant).
* `MeasureTheory.Measure.prod.instIsInvInvariantVolume`,
  `MeasureTheory.Measure.prod.instIsNegInvariantVolume`: the same for the product measure `volume`
  on a product of measure spaces.
-/

public section

namespace MeasureTheory.Measure

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H] [Inv G] [Inv H] [MeasurableInv G]
  [MeasurableInv H] (μ : Measure G) (ν : Measure H) [SFinite μ] [SFinite ν]

/-- The product of inversion-invariant s-finite measures is inversion-invariant. -/
@[to_additive /-- The product of negation-invariant s-finite measures is negation-invariant. -/]
instance prod.instIsInvInvariant [μ.IsInvInvariant] [ν.IsInvInvariant] :
    (μ.prod ν).IsInvInvariant :=
  ⟨((measurePreserving_inv μ).prod (measurePreserving_inv ν)).map_eq⟩

/-- The product measure `volume` on a product of measure spaces with inversion-invariant s-finite
`volume`s is inversion-invariant. -/
@[to_additive /-- The product measure `volume` on a product of measure spaces with
negation-invariant s-finite `volume`s is negation-invariant. -/]
instance prod.instIsInvInvariantVolume {G H : Type*} [MeasureSpace G] [MeasureSpace H] [Inv G]
    [Inv H] [MeasurableInv G] [MeasurableInv H] [SFinite (volume : Measure G)]
    [SFinite (volume : Measure H)] [(volume : Measure G).IsInvInvariant]
    [(volume : Measure H).IsInvInvariant] : (volume : Measure (G × H)).IsInvInvariant :=
  prod.instIsInvInvariant _ _

end MeasureTheory.Measure
