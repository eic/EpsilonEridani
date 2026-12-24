/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable sets cut out by strict comparisons of coordinates

Over a countable index type, sets of functions into a second-countable order-closed linear order
defined by countably many strict comparisons of coordinates are measurable in the product
σ-algebra, each comparison being measurable by `measurableSet_lt`:

* `EpsilonEridani.measurableSet_strictMono`: the strictly monotone functions. The ordered region
  of `EpsilonEridani.Mathematics.OrderedSimplexIntegral` is built from this fact.
* `EpsilonEridani.measurableSet_setOfPred_forall_lt`: the functions whose coordinate `i` is
  strictly larger than every other coordinate, the event that `i` wins a race of independent
  samples.
-/

@[expose] public section

namespace EpsilonEridani

open MeasureTheory

/-- Over a countable index type, the strictly monotone functions into a second-countable
order-closed linear order form a measurable set. -/
@[measurability]
lemma measurableSet_strictMono {ι α : Type*} [Countable ι] [Preorder ι]
    [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] :
    MeasurableSet {p : ι → α | StrictMono p} := by
  simp only [StrictMono, Set.ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- Over a countable index type, the functions into a second-countable order-closed linear order
whose coordinate `i` is strictly larger than every other coordinate form a measurable set. -/
@[measurability]
lemma measurableSet_setOfPred_forall_lt {ι α : Type*} [Countable ι]
    [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (i : ι) :
    MeasurableSet {x : ι → α | ∀ j, j ≠ i → x j < x i} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

end EpsilonEridani
