/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Almost every point of a closed interval lies in the open interval

When the endpoints `a` and `b` are null for `μ`, the closed interval `[a, b]` and the open interval
`(a, b)` agree `μ`-almost everywhere (`MeasureTheory.Ioo_ae_eq_Icc'`), so `μ.restrict [a, b]`-almost
every point lies in `(a, b)`. This is the form in which the fact enters a domination argument whose
bound holds only off the endpoints.

## Main statements

* `ae_restrict_Icc_mem_Ioo'`: on a partial order, for a null-measurable `[a, b]` with null
  endpoints, `μ.restrict [a, b]`-almost every point lies in `(a, b)`.
* `ae_restrict_Icc_mem_Ioo`: the same for a measure without atoms on singletons
  (`MeasureTheory.NullSingletonClass`) on an order-closed topological space, where `[a, b]` is
  closed and hence measurable.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

section PartialOrder

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ : Measure α} {a b : α}

/-- If the closed interval `[a, b]` is `μ`-null-measurable and the endpoints `a` and `b` are
`μ`-null, then `μ.restrict [a, b]`-almost every point lies in the open interval `(a, b)`. -/
theorem ae_restrict_Icc_mem_Ioo' (hab : NullMeasurableSet (Icc a b) μ) (ha : μ {a} = 0)
    (hb : μ {b} = 0) : ∀ᵐ x ∂μ.restrict (Icc a b), x ∈ Ioo a b := by
  filter_upwards [ae_restrict_mem₀ hab,
    ae_restrict_of_ae (Ioo_ae_eq_Icc' ha hb).mem_iff] with x hx h
  exact h.2 hx

end PartialOrder

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [PartialOrder α]
  [OrderClosedTopology α] [OpensMeasurableSpace α] {μ : Measure α} {a b : α}

/-- For a measure `μ` with null singletons on an order-closed topological space with measurable
open sets, `μ.restrict [a, b]`-almost every point lies in the open interval `(a, b)`. -/
theorem ae_restrict_Icc_mem_Ioo [NullSingletonClass μ] :
    ∀ᵐ x ∂μ.restrict (Icc a b), x ∈ Ioo a b :=
  ae_restrict_Icc_mem_Ioo' measurableSet_Icc.nullMeasurableSet (measure_singleton a)
    (measure_singleton b)

end EpsilonEridani
