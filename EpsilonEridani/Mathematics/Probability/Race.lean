/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Races of independent samples

Draw a sample `x : ι → α` from a finite product `Measure.pi μ` of measures on a linear order, and
call coordinate `i` the winner when `x i` is strictly larger than every other coordinate. This file
describes the winner:

* `EpsilonEridani.map_restrict_pi_setOfPred_forall_lt`: on the event that `i` wins, the winning
  value `x i` has law `μ i` with density `t ↦ ∏ j ≠ i, μ j (Iio t)`, the product of the
  `μ j`-masses of `Iio t`; when the `μ j` are probability measures, this is the probability that
  every other coordinate falls below `t`.
* `EpsilonEridani.ae_exists_forall_lt_pi`: if no factor has a point mass, almost surely some
  coordinate wins, so the winner is well defined.

The event that `i` wins is measurable by `EpsilonEridani.measurableSet_setOfPred_forall_lt`. A
parton shower's competing emission channels are such a race
(`EpsilonEridani.QFT.Shower.map_restrict_pi_emissionLaw`).

The proof of `map_restrict_pi_setOfPred_forall_lt`, which splits off the coordinate `i` with
`TauCeti.measurePreserving_piSplitAt` and integrates it out, and its section computation follow
TauCeti's exponential race, `TauCeti.Probability.map_restrict_pi_expMeasure` in
`TauCeti/Probability/Distributions/Exponential/Race.lean`, where the winner is the smallest
coordinate. The absence of ties is read off `TauCeti.Probability.ae_injective_pi`.
-/

public section

open MeasureTheory Measure Set

open scoped ENNReal

namespace EpsilonEridani

variable {ι α : Type*} [MeasurableSpace α] [LinearOrder α]

/-- Over a countable index type, the functions into a second-countable order-closed linear order
whose coordinate `i` is strictly larger than every other coordinate form a measurable set: the
event that coordinate `i` wins the race. -/
@[measurability]
theorem measurableSet_setOfPred_forall_lt [Countable ι] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [OpensMeasurableSpace α] (i : ι) :
    MeasurableSet {x : ι → α | ∀ j, j ≠ i → x j < x i} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- The section, at a value `t` of coordinate `i`, of the event that coordinate `i` wins at a value
in `s`, after splitting off the coordinate `i`: every other coordinate lies below `t`. -/
private theorem preimage_symm_piSplitAt_setOfPred_forall_lt [DecidableEq ι] (i : ι) (s : Set α)
    (t : α) :
    Prod.mk t ⁻¹' ((MeasurableEquiv.piSplitAt i fun _ : ι => α).symm ⁻¹'
        ((fun x : ι → α => x i) ⁻¹' s ∩ {x | ∀ j, j ≠ i → x j < x i})) =
      {_y | t ∈ s} ∩ univ.pi fun _ : {j // j ≠ i} => Iio t := by
  ext y
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Set.mem_pi,
    MeasurableEquiv.piSplitAt_symm_apply_self]
  refine and_congr_right fun _ => ⟨fun h j => ?_, fun h j hj => ?_⟩
  · simpa [j.property] using h j j.property
  · simpa [hj] using h ⟨j, hj⟩

/-- **The law of the winner of a race.** For a finite product of σ-finite measures `μ j` on a
linear order, on the event that coordinate `i` is strictly larger than every other coordinate, the
winning value `x i` has law `μ i` with density `t ↦ ∏ j ≠ i, μ j (Iio t)`, the product of the
`μ j`-masses of `Iio t`. When the `μ j` are probability measures, this density is the probability
that every other coordinate falls below `t`. -/
theorem map_restrict_pi_setOfPred_forall_lt [Fintype ι] [DecidableEq ι] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [OpensMeasurableSpace α]
    (μ : ι → Measure α) [∀ j, SigmaFinite (μ j)] (i : ι) :
    ((Measure.pi μ).restrict {x | ∀ j, j ≠ i → x j < x i}).map (fun x => x i) =
      (μ i).withDensity fun t => ∏ j : {j // j ≠ i}, μ j (Iio t) := by
  set N := Measure.pi fun j : {j // j ≠ i} => μ j
  have hW := measurableSet_setOfPred_forall_lt (α := α) i
  set e := MeasurableEquiv.piSplitAt i fun _ : ι => α
  ext s hs
  have hE := (measurable_pi_apply i hs).inter hW
  -- The section at `t` has the mass of the other coordinates all falling below `t`.
  have hsec (t : α) : N (Prod.mk t ⁻¹' (e.symm ⁻¹' ((fun x : ι → α => x i) ⁻¹' s ∩
      {x | ∀ j, j ≠ i → x j < x i}))) =
        s.indicator (fun t => ∏ j : {j // j ≠ i}, μ j (Iio t)) t := by
    rw [preimage_symm_piSplitAt_setOfPred_forall_lt]
    by_cases hts : t ∈ s
    · simp [hts, N, Measure.pi_pi]
    · simp [hts]
  -- Splitting off the coordinate `i` and integrating it out.
  rw [Measure.map_apply (measurable_pi_apply i) hs,
    Measure.restrict_apply (measurable_pi_apply i hs),
    ← (MeasurePreserving.symm e (TauCeti.measurePreserving_piSplitAt _ i)).measure_preimage
      hE.nullMeasurableSet,
    Measure.prod_apply (e.symm.measurable hE), lintegral_congr hsec, lintegral_indicator hs,
    withDensity_apply _ hs]

/-- **A race without point masses has a winner.** For a nonempty finite product of σ-finite
measures without point masses on a linear order, almost surely some coordinate is strictly larger
than every other coordinate. -/
theorem ae_exists_forall_lt_pi [Fintype ι] [Nonempty ι] [MeasurableEq α] (μ : ι → Measure α)
    [∀ j, SigmaFinite (μ j)] [∀ j, NullSingletonClass (μ j)] :
    ∀ᵐ x ∂Measure.pi μ, ∃ i, ∀ j, j ≠ i → x j < x i := by
  filter_upwards [TauCeti.Probability.ae_injective_pi μ] with x hx
  obtain ⟨i, hi⟩ := Finite.exists_max x
  exact ⟨i, fun j hj => (hi j).lt_of_ne fun h => hj (hx h)⟩

end EpsilonEridani
