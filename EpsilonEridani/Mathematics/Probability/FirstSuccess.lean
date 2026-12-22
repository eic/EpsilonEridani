/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# The first success in a sequence of independent trials

Run independent trials `ω 0, ω 1, …`, each with law `P` on a measurable space `β`, until one
lands in a measurable set `A` of positive probability. This file proves what the stopped run
produces. The trials are the coordinates of `Measure.infinitePi fun _ : ℕ => P` on the canonical
sequence space, the space of variates an algorithm with an unbounded number of draws reads from.
The first success is the hitting time `Function.hittingAfter ω A 0`, and the run reports the
number of failures `(Function.hittingAfter ω A 0).untopA` and the successful trial
`ω (Function.hittingAfter ω A 0).untopA`, the value of the coordinate process at that hitting
time in the sense of `MeasureTheory.stoppedValue`. The hitting time is a stopping time of the
coordinate filtration by `MeasureTheory.Adapted.isStoppingTime_hittingAfter`; its measurability is
`TauCeti.Probability.measurable_hittingAfter_coord`.

The answer is that the number of failures is geometric with success probability `P A`, the
successful trial has the conditional law `P[|A]`, and the two are independent. For rejection
sampling this says that the number of rejections measures the cost of a draw and carries no
information about the value drawn.

## Main results

* `EpsilonEridani.setOf_hittingAfter_eq_and_mem_eq_pi`: the event that the first success happens
  at trial `n` and lands in `B` is the cylinder on which trials `0, …, n - 1` miss `A` and trial
  `n` lands in `A ∩ B`.
* `EpsilonEridani.infinitePi_setOf_hittingAfter_eq_and_mem`: the first success happens at trial
  `n` and lands in `B` with probability `P Aᶜ ^ n * P (A ∩ B)`.
* `EpsilonEridani.ae_hittingAfter_ne_top_infinitePi`: when `P A ≠ 0`, a success happens almost
  surely.
* `EpsilonEridani.hasLaw_prodMk_untopA_hittingAfter_apply`: the joint law of the number of
  failures and the successful trial is `geometricMeasure p` times `P[|A]`, for `p = P.real A`.
* `EpsilonEridani.hasLaw_untopA_hittingAfter`, `EpsilonEridani.hasLaw_apply_untopA_hittingAfter`
  and `EpsilonEridani.indepFun_untopA_hittingAfter_apply`: its two marginals and their
  independence.
* `EpsilonEridani.integral_untopA_hittingAfter_add_one`: the expected number of trials, the
  successful one included, is `1 / P.real A`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third
  edition, Wiley (1968), §VI.2 and §XIII.1.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory

open scoped ENNReal

variable {β : Type*} [MeasurableSpace β] {P : Measure β} [IsProbabilityMeasure P] {A B : Set β}

omit [MeasurableSpace β] in
/-- **The first success at a given trial, as a cylinder.** The sequences whose first trial landing
in `A` is trial `n`, and lands in `B`, are those whose trials `0, …, n - 1` miss `A` and whose
trial `n` lands in `A ∩ B`. -/
theorem setOf_hittingAfter_eq_and_mem_eq_pi (A B : Set β) (n : ℕ) :
    {ω : ℕ → β | Function.hittingAfter ω A 0 = n ∧ ω n ∈ B} =
      Set.pi (Finset.range (n + 1) : Set ℕ) fun k => if k < n then Aᶜ else A ∩ B := by
  ext ω
  rw [Set.mem_ofPred_eq, Nat.cast_withTop]
  simp only [le_antisymm_iff, Function.hittingAfter_le_iff, Function.le_hittingAfter_iff,
    WithTop.coe_le_coe, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_Icc]
  grind

/-- **The first success at a given trial.** In a sequence of independent trials with law `P`, the
first trial landing in `A` is trial `n`, and it lands in `B`, with probability
`P Aᶜ ^ n * P (A ∩ B)`. -/
theorem infinitePi_setOf_hittingAfter_eq_and_mem (hA : MeasurableSet A) (hB : MeasurableSet B)
    (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => P) {ω | Function.hittingAfter ω A 0 = n ∧ ω n ∈ B} =
      P Aᶜ ^ n * P (A ∩ B) := by
  classical
  rw [setOf_hittingAfter_eq_and_mem_eq_pi, Measure.infinitePi_pi]
  · simp [Finset.prod_range_succ, apply_ite P, Finset.prod_ite_of_true, Finset.mem_range]
  · intro k _
    split_ifs
    exacts [hA.compl, hA.inter hB]

/-- **A success happens almost surely.** When `P A ≠ 0`, almost every sequence of independent
trials with law `P` eventually lands in `A`. -/
theorem ae_hittingAfter_ne_top_infinitePi (hA : MeasurableSet A) (hP : P A ≠ 0) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), Function.hittingAfter ω A 0 ≠ ⊤ := by
  classical
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := P Aᶜ) ?_)
    fun n => ?_) bot_le
  · rw [prob_compl_eq_one_sub hA]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hP
  · -- Never landing in `A` forces the first `n` trials to miss it.
    calc Measure.infinitePi (fun _ : ℕ => P) {ω | Function.hittingAfter ω A 0 = ⊤}
        ≤ Measure.infinitePi (fun _ : ℕ => P)
            (Set.pi (Finset.range n : Set ℕ) fun _ => Aᶜ) := by
          refine measure_mono fun ω hω k _ => ?_
          exact Function.hittingAfter_eq_top_iff.1 hω k (Nat.zero_le k)
      _ = P Aᶜ ^ n := by
          rw [Measure.infinitePi_pi _ fun _ _ => hA.compl, Finset.prod_const, Finset.card_range]

/-- The number of failures before the first success is measurable. -/
theorem measurable_untopA_hittingAfter (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → β => (Function.hittingAfter ω A 0).untopA :=
  (TauCeti.Probability.measurable_hittingAfter_coord hA 0).untopA

/-- The first successful trial is measurable. -/
theorem measurable_apply_untopA_hittingAfter (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → β => ω (Function.hittingAfter ω A 0).untopA :=
  (measurable_from_prod_countable_left (f := fun q : (ℕ → β) × ℕ => q.1 q.2)
    fun n => measurable_pi_apply n).comp
    (measurable_id.prodMk (measurable_untopA_hittingAfter hA))

/-- The success probability `P.real A` as a point of the unit interval. -/
private def successProb (P : Measure β) [IsProbabilityMeasure P] (A : Set β) : unitInterval :=
  ⟨P.real A, measureReal_nonneg, measureReal_le_one⟩

/-- The success probability is `P.real A` as a real number. -/
@[simp] private theorem coe_successProb : (successProb P A : ℝ) = P.real A := Subtype.coe_mk _ _

/-- A success probability `p = P.real A` is nonzero exactly when `A` has nonzero measure. -/
private theorem ne_zero_iff_of_measureReal_eq {p : unitInterval} (hp : P.real A = p) :
    p ≠ 0 ↔ P A ≠ 0 := by
  rw [← unitInterval.coe_ne_zero, ← hp, measureReal_ne_zero_iff]

/-- The success probability is nonzero when `A` has nonzero measure. -/
private theorem successProb_ne_zero (hP : P A ≠ 0) : successProb P A ≠ 0 :=
  (ne_zero_iff_of_measureReal_eq coe_successProb.symm).2 hP

/-- The geometric law with success probability `p = P.real A` gives `n` failures the probability
`P Aᶜ ^ n * P A` of `n` misses followed by a hit. -/
private theorem geometricMeasure_singleton_eq_measure_compl_pow_mul (hA : MeasurableSet A)
    {p : unitInterval} (hp : P.real A = p) (hp0 : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n} = P Aᶜ ^ n * P A := by
  have h1p : (0 : ℝ) ≤ 1 - P.real A := sub_nonneg.2 measureReal_le_one
  rw [geometricMeasure_singleton hp0, ← hp, prob_compl_eq_one_sub hA]
  simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_sub, h1p, ofReal_measureReal]

/-- **The law of the first success.** In a sequence of independent trials with law `P`, the number
of failures before the first trial landing in `A` and that successful trial have the joint law
`geometricMeasure p` times `P[|A]`, where `p = P.real A` is the success probability, here assumed
nonzero. The count is therefore geometric, the successful trial has the conditional law `P[|A]`,
and the two are independent. -/
theorem hasLaw_prodMk_untopA_hittingAfter_apply (hA : MeasurableSet A) {p : unitInterval}
    (hp : P.real A = p) (hp0 : p ≠ 0) :
    HasLaw (fun ω : ℕ → β =>
        ((Function.hittingAfter ω A 0).untopA, ω (Function.hittingAfter ω A 0).untopA))
      ((geometricMeasure p).prod P[|A]) (Measure.infinitePi fun _ : ℕ => P) := by
  have hP0 : P A ≠ 0 := (ne_zero_iff_of_measureReal_eq hp).1 hp0
  have hτ := TauCeti.Probability.measurable_hittingAfter_coord hA 0 (α := β)
  have hΦ : Measurable fun ω : ℕ → β =>
      ((Function.hittingAfter ω A 0).untopA, ω (Function.hittingAfter ω A 0).untopA) :=
    (measurable_untopA_hittingAfter hA).prodMk (measurable_apply_untopA_hittingAfter hA)
  refine ⟨hΦ.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hΦ hS, Measure.prod_apply hS, lintegral_countable']
  -- Off the null event of no success, the preimage splits along the value of the hitting time.
  have hae : (fun ω : ℕ → β =>
        ((Function.hittingAfter ω A 0).untopA, ω (Function.hittingAfter ω A 0).untopA)) ⁻¹' S
      =ᵐ[Measure.infinitePi fun _ : ℕ => P]
        ⋃ n : ℕ, {ω | Function.hittingAfter ω A 0 = n ∧ ω n ∈ Prod.mk n ⁻¹' S} := by
    filter_upwards [ae_hittingAfter_ne_top_infinitePi hA hP0] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    -- At a sequence first succeeding at trial `m`, both sides say `(m, ω m) ∈ S`.
    rw [← hm, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    simp
  rw [measure_congr hae, measure_iUnion]
  · -- Term by term, both sides are `P Aᶜ ^ n * P (A ∩ Sₙ)` once `p` is written through `P A`.
    refine tsum_congr fun n => ?_
    rw [infinitePi_setOf_hittingAfter_eq_and_mem hA (measurable_prodMk_left hS),
      geometricMeasure_singleton_eq_measure_compl_pow_mul hA hp hp0, cond_apply hA]
    -- Cancel `(P A)⁻¹` against the successful trial's `P A`.
    calc P Aᶜ ^ n * P (A ∩ Prod.mk n ⁻¹' S)
        = (P A)⁻¹ * P A * (P Aᶜ ^ n * P (A ∩ Prod.mk n ⁻¹' S)) := by
          rw [ENNReal.inv_mul_cancel hP0 (measure_ne_top P A), one_mul]
      _ = _ := by ring
  · intro i j hij
    exact Set.disjoint_left.2 fun ω hi hj => hij (WithTop.coe_injective (hi.1.symm.trans hj.1))
  · intro n
    exact (hτ (measurableSet_singleton _)).inter
      (measurable_pi_apply n (measurable_prodMk_left hS))

/-- **The number of failures is geometric.** In a sequence of independent trials with law `P`, the
number of failures before the first trial landing in `A` has the geometric law with success
probability `p = P.real A`, here assumed nonzero. -/
theorem hasLaw_untopA_hittingAfter (hA : MeasurableSet A) {p : unitInterval} (hp : P.real A = p)
    (hp0 : p ≠ 0) :
    HasLaw (fun ω : ℕ → β => (Function.hittingAfter ω A 0).untopA) (geometricMeasure p)
      (Measure.infinitePi fun _ : ℕ => P) := by
  have := cond_isProbabilityMeasure (μ := P) ((ne_zero_iff_of_measureReal_eq hp).1 hp0)
  have hfst : HasLaw Prod.fst (geometricMeasure p) ((geometricMeasure p).prod P[|A]) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  exact hfst.comp (hasLaw_prodMk_untopA_hittingAfter_apply hA hp hp0)

/-- **The successful trial has the conditional law.** In a sequence of independent trials with law
`P`, the first trial landing in `A` has the law `P[|A]`, provided `P A ≠ 0`. -/
theorem hasLaw_apply_untopA_hittingAfter (hA : MeasurableSet A) (hP : P A ≠ 0) :
    HasLaw (fun ω : ℕ → β => ω (Function.hittingAfter ω A 0).untopA) P[|A]
      (Measure.infinitePi fun _ : ℕ => P) := by
  have hp0 := successProb_ne_zero hP
  exact HasLaw.comp (hX := hasLaw_prodMk_untopA_hittingAfter_apply hA coe_successProb.symm hp0)
    ⟨measurable_snd.aemeasurable, by simp⟩

/-- **The count carries no information about the success.** In a sequence of independent trials
with law `P`, the number of failures before the first trial landing in `A` is independent of that
successful trial, provided `P A ≠ 0`. -/
theorem indepFun_untopA_hittingAfter_apply (hA : MeasurableSet A) (hP : P A ≠ 0) :
    IndepFun (fun ω : ℕ → β => (Function.hittingAfter ω A 0).untopA)
      (fun ω => ω (Function.hittingAfter ω A 0).untopA) (Measure.infinitePi fun _ : ℕ => P) := by
  have hp0 := successProb_ne_zero hP
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_untopA_hittingAfter hA coe_successProb.symm hp0)
    (hasLaw_apply_untopA_hittingAfter hA hP)).2
    (hasLaw_prodMk_untopA_hittingAfter_apply hA coe_successProb.symm hp0)

/-- **The expected number of trials.** In a sequence of independent trials with law `P`, the
expected number of trials up to and including the first one landing in `A` is `1 / P.real A`,
provided `P A ≠ 0`. -/
theorem integral_untopA_hittingAfter_add_one (hA : MeasurableSet A) (hP : P A ≠ 0) :
    ∫ ω, (((Function.hittingAfter ω A 0).untopA : ℕ) + 1 : ℝ)
        ∂Measure.infinitePi (fun _ : ℕ => P) = (P.real A)⁻¹ := by
  have hlaw := (hasLaw_untopA_hittingAfter hA coe_successProb.symm
    (successProb_ne_zero hP)).integral_comp
    (f := fun k : ℕ => (k : ℝ) + 1) (by fun_prop)
  rw [Function.comp_def] at hlaw
  have hmean : ∫ k : ℕ, (k : ℝ) ∂geometricMeasure (successProb P A) =
      (1 - (successProb P A : ℝ)) / successProb P A := by
    rw [← TauCeti.Probability.integral_id_map_cast_geometricMeasure,
      integral_map (f := fun x : ℝ => x) (measurable_of_countable _).aemeasurable
        aestronglyMeasurable_id]
  rw [hlaw, integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    hmean, coe_successProb]
  have hpos : P.real A ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P A)).2 hP
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  field_simp
  ring

end EpsilonEridani
