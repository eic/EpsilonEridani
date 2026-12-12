/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Further facts about the uniform measure

This file extends `TauCeti.Probability.Distributions.Uniform.Basic` with the facts about the
uniform law needed to thin a proposal by an independent uniform variate: keep a draw `x` when a
standard uniform variate lies below `a x`. That is the mechanism behind acceptance–rejection
sampling, analysed in `EpsilonEridani.Mathematics.Probability.AcceptReject`, and the worked
examples there integrate continuous targets against the standard uniform law.

## Main results

* `EpsilonEridani.uniformMeasure_Iic`: the uniform measure of a closed lower tail, the companion
  of `TauCeti.Probability.uniformMeasure_Iio`.
* `EpsilonEridani.uniformMeasure_Ioc`: the uniform measure of a half-open interval `Set.Ioc c d`,
  with no hypothesis on the measured interval's endpoints `c` and `d`. Both this result and
  `uniformMeasure_Iic` describe a law `uniformMeasure a b` on a nondegenerate interval
  `Set.Ioc a b`, that is with `a < b`.
* `EpsilonEridani.uniformMeasure_ne_zero_of_Ioc_subset`: a set containing a half-open interval
  that overlaps `Set.Ioc a b` in a nonempty interval has nonzero uniform measure.
* `EpsilonEridani.lintegral_ofReal_uniformMeasure`: the lower integral of an integrable,
  almost everywhere nonnegative function against the uniform law on `Set.Ioc a b` (with
  `a ≤ b`), as an interval integral divided by the interval length.
* `ContinuousOn.lintegral_ofReal_uniformMeasure`: the same for a function continuous on
  `[a, b]` and nonnegative on `Set.Ioc a b`, with integrability and nonnegativity supplied.
* `MeasureTheory.Measure.fst_restrict_setOf_le_prod_uniformMeasure_zero_one`: thinning by a
  uniform variate. Keeping a proposal `x` when an independent standard uniform variate lies
  below `a x` multiplies its law by the density `min (a x) 1`, clipped at `0`. It specialises
  `MeasureTheory.Measure.map_fst_restrict_prod_eq_withDensity` from
  `TauCeti.MeasureTheory.Measure.Prod` to the slice `Set.Iic (a x)` of the standard uniform law.
* `MeasureTheory.Measure.fst_restrict_setOf_lt_prod_uniformMeasure_zero_one`: the complementary
  thinning. Keeping `x` when the uniform variate lies above `a x` multiplies its law by the
  density `min (1 - a x) 1`, clipped at `0`; the two thinnings partition the proposal.
-/

public section

open MeasureTheory TauCeti.Probability

namespace EpsilonEridani

/-- The uniform measure of a closed lower tail: the fraction of `Set.Ioc a b` lying below `t`,
which is `0` below the interval and `1` above it. -/
theorem uniformMeasure_Iic {a b : ℝ} (hab : a < b) (t : ℝ) :
    uniformMeasure a b (Set.Iic t) = ENNReal.ofReal ((min t b - a) / (b - a)) := by
  have hset : Set.Iic t ∩ Set.Ioc a b = Set.Ioc a (min t b) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    tauto
  rw [uniformMeasure_apply, hset, Real.volume_Ioc,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hab), ENNReal.div_eq_inv_mul]

/-- The uniform measure of a half-open interval `Set.Ioc c d`: the length of its overlap with
`Set.Ioc a b`, divided by the length of `Set.Ioc a b`. No hypothesis on `c` and `d` is needed:
an interval disjoint from `Set.Ioc a b` has measure `0`. -/
theorem uniformMeasure_Ioc {a b : ℝ} (hab : a < b) (c d : ℝ) :
    uniformMeasure a b (Set.Ioc c d) = ENNReal.ofReal ((min d b - max c a) / (b - a)) := by
  have hset : Set.Ioc c d ∩ Set.Ioc a b = Set.Ioc (max c a) (min d b) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [uniformMeasure_apply, hset, Real.volume_Ioc,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hab), ENNReal.div_eq_inv_mul]

/-- A set `s` containing a half-open interval `Set.Ioc c d` whose overlap with `Set.Ioc a b` is
nonempty, that is with `max c a < min d b`, has nonzero uniform measure. The hypothesis forces
`a < b`. -/
theorem uniformMeasure_ne_zero_of_Ioc_subset {a b c d : ℝ} {s : Set ℝ}
    (hcd : max c a < min d b) (h : Set.Ioc c d ⊆ s) : uniformMeasure a b s ≠ 0 := by
  have hab : a < b := (le_max_right c a).trans_lt (hcd.trans_le (min_le_right d b))
  refine (lt_of_lt_of_le ?_ (measure_mono h)).ne'
  rw [uniformMeasure_Ioc hab, ENNReal.ofReal_pos]
  exact div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)

/-- The lower integral of an integrable, almost everywhere nonnegative `f` against the uniform
law on `Set.Ioc a b` (with `a ≤ b`) is the interval integral of `f` over `[a, b]` divided by the
interval length. Both sides are `0` when `a = b`. -/
theorem lintegral_ofReal_uniformMeasure {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Integrable f (uniformMeasure a b)) (hf₀ : 0 ≤ᵐ[uniformMeasure a b] f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂uniformMeasure a b =
      ENNReal.ofReal ((∫ x in a..b, f x) / (b - a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf₀,
    TauCeti.Probability.integral_uniformMeasure hab, smul_eq_mul, inv_mul_eq_div]

end EpsilonEridani

/-- The lower integral of a function `f` continuous on `[a, b]` and nonnegative on
`Set.Ioc a b` against the uniform law on `Set.Ioc a b` (with `a ≤ b`) is the interval integral of
`f` over `[a, b]` divided by the interval length: `EpsilonEridani.lintegral_ofReal_uniformMeasure`
with its integrability and almost-everywhere nonnegativity hypotheses discharged. -/
theorem ContinuousOn.lintegral_ofReal_uniformMeasure {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) (hf₀ : ∀ x ∈ Set.Ioc a b, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂uniformMeasure a b =
      ENNReal.ofReal ((∫ x in a..b, f x) / (b - a)) :=
  EpsilonEridani.lintegral_ofReal_uniformMeasure hab
    (integrable_uniformMeasure (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
    (ae_mem_Ioc_uniformMeasure.mono hf₀)

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- **Thinning by a uniform variate.** Draw `x` from `ν` and an independent standard uniform
variate `u`, and keep `x` when `u ≤ a x`. The kept part of the law of `x` is `ν` with density
`min (a x) 1`, read as `0` where `a x` is negative. This specialises
`MeasureTheory.Measure.map_fst_restrict_prod_eq_withDensity` from
`TauCeti.MeasureTheory.Measure.Prod` to the slice `Set.Iic (a x)` of the standard uniform law. -/
theorem fst_restrict_setOf_le_prod_uniformMeasure_zero_one (ν : Measure α) {a : α → ℝ}
    (ha : Measurable a) :
    ((ν.prod (uniformMeasure 0 1)).restrict {p | p.2 ≤ a p.1}).fst =
      ν.withDensity fun x => ENNReal.ofReal (min (a x) 1) := by
  have hs : MeasurableSet {p : α × ℝ | p.2 ≤ a p.1} :=
    measurableSet_le measurable_snd (ha.comp measurable_fst)
  rw [Measure.fst, map_fst_restrict_prod_eq_withDensity ν (uniformMeasure 0 1) hs]
  congr 1
  funext x
  have hslice : Prod.mk x ⁻¹' {p : α × ℝ | p.2 ≤ a p.1} = Set.Iic (a x) := by
    ext u
    simp
  rw [hslice, EpsilonEridani.uniformMeasure_Iic zero_lt_one]
  simp

/-- **Thinning by the complementary event.** Draw `x` from `ν` and an independent standard
uniform variate `u`, and keep `x` when `a x < u`, the event that
`fst_restrict_setOf_le_prod_uniformMeasure_zero_one` discards. The kept part of the law of `x` is
`ν` with density `min (1 - a x) 1`, read as `0` where `1 - a x` is negative. -/
theorem fst_restrict_setOf_lt_prod_uniformMeasure_zero_one (ν : Measure α) {a : α → ℝ}
    (ha : Measurable a) :
    ((ν.prod (uniformMeasure 0 1)).restrict {p | a p.1 < p.2}).fst =
      ν.withDensity fun x => ENNReal.ofReal (min (1 - a x) 1) := by
  have hs : MeasurableSet {p : α × ℝ | a p.1 < p.2} :=
    measurableSet_lt (ha.comp measurable_fst) measurable_snd
  rw [Measure.fst, map_fst_restrict_prod_eq_withDensity ν (uniformMeasure 0 1) hs]
  congr 1
  funext x
  have hslice : Prod.mk x ⁻¹' {p : α × ℝ | a p.1 < p.2} = (Set.Iic (a x))ᶜ := by
    ext u
    simp
  rw [hslice, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    EpsilonEridani.uniformMeasure_Iic zero_lt_one, sub_zero, sub_zero, div_one]
  rcases le_total (a x) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos (min_le_of_left_le h), tsub_zero,
      min_eq_right (by linarith), ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (le_min h zero_le_one),
      min_eq_left (by linarith : 1 - a x ≤ 1)]
    rcases le_total (a x) 1 with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, sub_self, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (by linarith)]

end MeasureTheory.Measure
