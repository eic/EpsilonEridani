/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Lower integrals against the counting measure of a multiset

The counting measure `∑_{x ∈ s} δₓ` of a multiset `s` is `(s.map Measure.dirac).sum`, as in
`TauCeti.MeasureTheory.Measure.Dirac`. Lower integration against it is summation over `s`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Multiset

variable {X : Type*} [MeasurableSpace X]

/-- The lower integral of `f` against the counting measure of a multiset is the sum of `f` over
the multiset, with multiplicity. -/
@[simp]
theorem lintegral_sum_map_dirac [MeasurableSingletonClass X] (s : Multiset X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [lintegral_add_measure, ih]

end Multiset
