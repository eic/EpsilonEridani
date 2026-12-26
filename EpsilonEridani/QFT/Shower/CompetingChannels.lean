/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Shower.Emission.Scale
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
import EpsilonEridani.Mathematics.Probability.Race
import TauCeti.Probability.Distributions.Relations

/-!
# Competing emission channels

A parton that can branch through several channels `j : ι`, with emission kernels `K j`, is
evolved in a shower by proposing a scale from each channel independently, each from its own
Sudakov emission law `emissionLaw (K j) T`, and keeping the largest proposal: the scale runs
downward from the hard scale `T`, so the largest proposal is the first emission. This file proves
that the competition samples the combined emission law and picks the channel with the right
probability.

* `map_iSup_pi_emissionLaw`: the largest of independent scales drawn from `emissionLaw (K j) T`
  has law `emissionLaw (∑ j, K j) T`. The distribution functions multiply, and the Sudakov factor
  of a sum of kernels is the product of the Sudakov factors (`sudakov_sum`).
  `hasLaw_iSup_emissionLaw` is the same statement for an independent family of random scales.
* `map_restrict_pi_emissionLaw`: on the event that channel `i` proposes strictly above every
  other channel, its scale has density `K i t * sudakov (∑ j, K j) t T` below `T`. This is the
  law of the winner of a race, `EpsilonEridani.map_restrict_pi_setOfPred_forall_lt`, with the
  other channels' distribution functions read as Sudakov factors. Equivalently
  (`map_restrict_pi_emissionLaw_eq_withDensity_div`), it is `emissionLaw (∑ j, K j) T` with
  density `K i t / ∑ j, K j t`: given that the first emission happens at the scale `t`, it is in
  channel `i` with probability `K i t / ∑ j, K j t`. Channel `i` wins with total probability
  `∫ K i t * sudakov (∑ j, K j) t T` over the scales below `T`
  (`pi_emissionLaw_setOfPred_forall_lt`).

Almost surely one channel proposes strictly above all the others, so the winning channel is well
defined: this is `EpsilonEridani.ae_exists_forall_lt_pi` applied to the emission laws, which holds
for any kernels, since each `emissionLaw (K j) T` is σ-finite and has a density, so gives no mass
to a single scale.

The kernels are taken non-negative below `T`, with divergent integrals as the scale falls, which is
what makes each `emissionLaw (K j) T` a probability measure. The winning-channel results need the
divergence, and the non-negativity outside `map_restrict_pi_emissionLaw_eq_withDensity_div`, only
for the channels other than the winner `i`. The winner's kernel is only assumed integrable between
each scale below `T` and `T`. It need be neither non-negative nor divergent, so its emission law
need not be a probability measure; it is a sub-probability measure when `K i` is non-negative below
`T`.

For a kernel `K j` continuous and non-negative at all scales, with a continuous overestimate
`G j ≥ K j`, the kernel-composition model of the veto algorithm has the same law
`emissionLaw (K j) T` (`EpsilonEridani.QFT.Shower.vetoLaw_apply`), so the statements apply to
proposals produced that way as well. For constant kernels, read in the
decrement `T - t`, this is the race of exponential clocks of
`TauCeti/Probability/Distributions/Exponential/Race.lean`, which the winning-channel part of this
file adapts: the general race law behind `map_restrict_pi_emissionLaw` follows
`TauCeti.Probability.map_restrict_pi_expMeasure` (see the module
`EpsilonEridani.Mathematics.Probability.Race`), and the proof of
`pi_emissionLaw_setOfPred_forall_lt` follows
`TauCeti.Probability.pi_expMeasure_setOf_forall_lt`. The law of the largest proposal is read off
`TauCeti.Probability.cdf_map_max_pi`.

## Main results

* `EpsilonEridani.QFT.Shower.map_iSup_pi_emissionLaw` and
  `EpsilonEridani.QFT.Shower.hasLaw_iSup_emissionLaw`: the largest proposal has the emission law
  of the summed kernel.
* `EpsilonEridani.QFT.Shower.map_restrict_pi_emissionLaw` and
  `EpsilonEridani.QFT.Shower.map_restrict_pi_emissionLaw_eq_withDensity_div`: the law of the
  winning scale on the event that a given channel wins.
* `EpsilonEridani.QFT.Shower.pi_emissionLaw_setOfPred_forall_lt`: the probability that a given
  channel wins.

## References

* A. Buckley et al., *General-purpose event generators for LHC physics*, Phys. Rep. 504 (2011)
  145, for the parton shower as competing branching channels.
* S. Plätzer and M. Sjödahl, *The Sudakov veto algorithm reloaded*, Eur. Phys. J. Plus 127 (2012)
  26, for the competition of several Sudakov processes.
-/

public section

open MeasureTheory Measure Set Filter Topology ProbabilityTheory

open scoped ENNReal

namespace EpsilonEridani

namespace QFT

namespace Shower

variable {ι : Type*} [Fintype ι] {K : ι → ℝ → ℝ} {T : ℝ}

/-! ### The summed kernel -/

private theorem intervalIntegrable_sum (hK : ∀ j, ∀ t ≤ T, IntervalIntegrable (K j) volume t T) :
    ∀ t ≤ T, IntervalIntegrable (∑ j, K j) volume t T := fun t ht =>
  IntervalIntegrable.sum _ fun j _ => hK j t ht

private theorem sum_nonneg_of_nonneg (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t) :
    ∀ t < T, 0 ≤ (∑ j, K j) t := fun t ht => by
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun j _ => hK0 j t ht

/-- The integral of the summed kernel diverges as the scale falls, as soon as that of one channel
does. -/
private theorem tendsto_integral_sum_atTop
    (hK : ∀ j, ∀ t ≤ T, IntervalIntegrable (K j) volume t T)
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t) {i : ι}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K i s) atBot atTop) :
    Tendsto (fun t => ∫ s in t..T, (∑ j, K j) s) atBot atTop := by
  simpa only [Finset.sum_apply] using intervalIntegral.tendsto_integral_finsetSum_atBot_atTop
    (Finset.mem_univ i) (fun j _ => hK j)
    (fun j _ => hK0 j) hdiv

/-- The emission law of the summed kernel `∑ j, K j` is a probability measure when every channel's
kernel is non-negative below the hard scale and integrable between each scale below it and the hard
scale, and the integral of one of them diverges as the scale falls. -/
theorem isProbabilityMeasure_emissionLaw_sum
    (hK : ∀ j, ∀ t ≤ T, IntervalIntegrable (K j) volume t T)
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t) {i : ι}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K i s) atBot atTop) :
    IsProbabilityMeasure (emissionLaw (∑ j, K j) T) :=
  isProbabilityMeasure_emissionLaw (sum_nonneg_of_nonneg hK0)
    (tendsto_integral_sum_atTop hK hK0 hdiv)

/-- The distribution function of the emission law of the summed kernel `∑ j, K j` is
`emissionCDF (∑ j, K j) T` when every channel's kernel is non-negative below the hard scale and
integrable between each scale below it and the hard scale, and the integral of one of them diverges
as the scale falls. -/
theorem cdf_emissionLaw_sum
    (hK : ∀ j, ∀ t ≤ T, IntervalIntegrable (K j) volume t T)
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t) {i : ι}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K i s) atBot atTop) :
    cdf (emissionLaw (∑ j, K j) T) = emissionCDF (∑ j, K j) T :=
  cdf_emissionLaw (sum_nonneg_of_nonneg hK0)
    (tendsto_integral_sum_atTop hK hK0 hdiv)

/-! ### The largest proposal -/

/-- **Competing channels sample the summed kernel.** If the scales of the channels `j : ι` are
drawn independently from their emission laws `emissionLaw (K j) T`, the largest of them has the
emission law of the summed kernel `∑ j, K j`. -/
theorem map_iSup_pi_emissionLaw [Nonempty ι] (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    (Measure.pi fun j => emissionLaw (K j) T).map (fun x => ⨆ j, x j) =
      emissionLaw (∑ j, K j) T := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hK (j : ι) (t : ℝ) (ht : t ≤ T) :=
    intervalIntegrable_of_tendsto_integral_atBot_atTop (hdiv j) ht
  have _ (j : ι) := isProbabilityMeasure_emissionLaw (hK0 j) (hdiv j)
  have := isProbabilityMeasure_emissionLaw_sum hK hK0 (hdiv i)
  have hmax : (fun x : ι → ℝ => ⨆ j, x j) =
      fun x => Finset.univ.sup' Finset.univ_nonempty fun j => x j :=
    funext fun x => (Finset.sup'_univ_eq_ciSup x).symm
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  rw [hmax, TauCeti.Probability.cdf_map_max_pi,
    cdf_emissionLaw_sum hK hK0 (hdiv i)]
  simp only [cdf_emissionLaw (hK0 _) (hdiv _), emissionCDF_apply]
  exact (sudakov_sum fun j _ => hK j _ (min_le_right x T)).symm

/-- **Competing channels sample the summed kernel**, for random scales: if the scales `τ j` of the
channels are independent, with laws `emissionLaw (K j) T`, the largest of them has law
`emissionLaw (∑ j, K j) T`. -/
theorem hasLaw_iSup_emissionLaw [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ι → Ω → ℝ} (hτ : ∀ j, HasLaw (τ j) (emissionLaw (K j) T) P) (hind : iIndepFun τ P)
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    HasLaw (fun ω => ⨆ j, τ j ω) (emissionLaw (∑ j, K j) T) P :=
  HasLaw.comp (Y := fun x : ι → ℝ => ⨆ j, x j) ⟨(Measurable.iSup measurable_pi_apply).aemeasurable,
    map_iSup_pi_emissionLaw hK0 hdiv⟩ (hind.hasLaw_pi hτ)

/-! ### The winning channel -/

omit [Fintype ι] in
/-- Every channel's kernel is integrable up to the hard scale: the winner's by assumption, the
others' because their integrals diverge. -/
private theorem intervalIntegrable_of_tendsto_of_ne {i : ι}
    (hKi : ∀ t ≤ T, IntervalIntegrable (K i) volume t T)
    (hdiv : ∀ j, j ≠ i → Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) (j : ι) :
    ∀ t ≤ T, IntervalIntegrable (K j) volume t T := fun t ht => by
  rcases eq_or_ne j i with rfl | hj
  · exact hKi t ht
  · exact intervalIntegrable_of_tendsto_integral_atBot_atTop (hdiv j hj) ht

/-- **The law of the winning scale.** On the event that channel `i` proposes strictly above every
other channel, its scale has density `K i t * sudakov (∑ j, K j) t T` on the scales below `T`:
the rate of channel `i` times the Sudakov factor of the summed kernel, which is, for a
non-negative `K i`, the probability that no channel at all emits above `t`. -/
theorem map_restrict_pi_emissionLaw (i : ι)
    (hKi : ∀ t ≤ T, IntervalIntegrable (K i) volume t T)
    (hK0 : ∀ j, j ≠ i → ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, j ≠ i → Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    ((Measure.pi fun j => emissionLaw (K j) T).restrict {x | ∀ j, j ≠ i → x j < x i}).map
        (fun x => x i) =
      (volume.restrict (Iic T)).withDensity fun t =>
        ENNReal.ofReal (K i t * sudakov (∑ j, K j) t T) := by
  classical
  have hK := intervalIntegrable_of_tendsto_of_ne hKi hdiv
  -- The probability that every channel other than `i` proposes below `t`.
  set g : ℝ → ℝ≥0∞ := fun t => ∏ j : {j // j ≠ i}, emissionLaw (K j) T (Iio t)
  have hg : Measurable g := Finset.measurable_prod _ fun j _ =>
    Monotone.measurable (f := fun t => emissionLaw (K j) T (Iio t)) fun _ _ hab =>
      measure_mono (Iio_subset_Iio hab)
  -- Below `T`, `g` is the product of the other channels' Sudakov factors.
  have hgT (t : ℝ) (ht : t ≤ T) :
      g t = ENNReal.ofReal (∏ j : {j // j ≠ i}, sudakov (K j) t T) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ => (sudakov_pos _ _ _).le]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [measure_congr Iio_ae_eq_Iic, emissionLaw_Iic (hK0 j j.property) (hdiv j j.property) t,
      emissionCDF_of_le ht]
  rw [map_restrict_pi_setOfPred_forall_lt, emissionLaw_def (K i),
    ← withDensity_mul₀ (aemeasurable_ofReal_mul_sudakov
        (aestronglyMeasurable_restrict_Iic_of_intervalIntegrable hKi).aemeasurable hKi)
      hg.aemeasurable]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun t ht => ?_)
  dsimp only
  rw [Pi.mul_apply, hgT t ht, ← ENNReal.ofReal_mul' (Finset.prod_nonneg fun j _ =>
      (sudakov_pos _ _ _).le),
    sudakov_sum fun j _ => hK j t ht,
    Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_assoc]

/-- **The winning channel, given the scale.** On the event that channel `i` proposes strictly above
every other channel, its scale has law `emissionLaw (∑ j, K j) T` with density
`K i t / ∑ j, K j t`: the first emission is drawn from the summed kernel, and given that it happens
at the scale `t`, it is in channel `i` with probability `K i t / ∑ j, K j t`. -/
theorem map_restrict_pi_emissionLaw_eq_withDensity_div (i : ι)
    (hKi : ∀ t ≤ T, IntervalIntegrable (K i) volume t T) (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, j ≠ i → Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    ((Measure.pi fun j => emissionLaw (K j) T).restrict {x | ∀ j, j ≠ i → x j < x i}).map
        (fun x => x i) =
      (emissionLaw (∑ j, K j) T).withDensity fun t =>
        ENNReal.ofReal (K i t / ∑ j, K j t) := by
  have hKs := intervalIntegrable_sum (intervalIntegrable_of_tendsto_of_ne hKi hdiv)
  have hKim := (aestronglyMeasurable_restrict_Iic_of_intervalIntegrable hKi).aemeasurable
  have hKsm := (aestronglyMeasurable_restrict_Iic_of_intervalIntegrable hKs).aemeasurable
  have hg : AEMeasurable (fun t => ENNReal.ofReal (K i t / ∑ j, K j t))
      (volume.restrict (Iic T)) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (hKim.div ?_)
    rw [← Finset.sum_fn]
    exact hKsm
  rw [map_restrict_pi_emissionLaw i hKi (fun j _ => hK0 j) hdiv, emissionLaw_def,
    ← withDensity_mul₀ (aemeasurable_ofReal_mul_sudakov hKsm hKs) hg]
  refine withDensity_congr_ae ?_
  rw [← restrict_congr_set Iio_ae_eq_Iic]
  refine (ae_restrict_mem measurableSet_Iio).mono fun t (ht : t < T) => ?_
  have hi : 0 ≤ K i t := hK0 i t ht
  have hle : K i t ≤ ∑ j, K j t :=
    Finset.single_le_sum (fun j _ => hK0 j t ht) (Finset.mem_univ i)
  dsimp only
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul' (div_nonneg hi (hi.trans hle)), Finset.sum_apply]
  congr 1
  rcases (hi.trans hle).eq_or_lt with h0 | hpos
  · rw [le_antisymm (hle.trans h0.symm.le) hi, ← h0]
    simp
  · field_simp

/-- **The probability that a channel wins.** The event that channel `i` proposes strictly above
every other channel has mass `∫ K i t * sudakov (∑ j, K j) t T` over the scales `t` below `T`. This
is its probability when `K i` is also non-negative below `T` with a divergent integral, so that
every emission law is a probability measure. -/
theorem pi_emissionLaw_setOfPred_forall_lt (i : ι)
    (hKi : ∀ t ≤ T, IntervalIntegrable (K i) volume t T)
    (hK0 : ∀ j, j ≠ i → ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, j ≠ i → Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    Measure.pi (fun j => emissionLaw (K j) T) {x | ∀ j, j ≠ i → x j < x i} =
      ∫⁻ t in Iic T, ENNReal.ofReal (K i t * sudakov (∑ j, K j) t T) := by
  have h := congrArg (· univ) (map_restrict_pi_emissionLaw i hKi hK0 hdiv)
  simpa only [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h

end Shower

end QFT

end EpsilonEridani
