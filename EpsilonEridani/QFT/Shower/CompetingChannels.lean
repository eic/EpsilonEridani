/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Shower.EmissionScale
import TauCeti.MeasureTheory.Constructions.Pi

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
  other channel, its scale has density `K i t * sudakov (∑ j, K j) t T` below `T`. Equivalently
  (`map_restrict_pi_emissionLaw_eq_withDensity_div`), it is `emissionLaw (∑ j, K j) T` with
  density `K i t / ∑ j, K j t`: given that the first emission happens at the scale `t`, it is in
  channel `i` with probability `K i t / ∑ j, K j t`. Channel `i` wins with total probability
  `∫ K i t * sudakov (∑ j, K j) t T` over the scales below `T`
  (`pi_emissionLaw_setOfPred_forall_lt`).
* `ae_exists_forall_lt_pi_emissionLaw`: almost surely one channel proposes strictly above all
  the others, so the winning channel is well defined.

The kernels are taken continuous and non-negative below `T`, with divergent integrals as the
scale falls, which is what makes each `emissionLaw (K j) T` a probability measure. The
kernel-composition model of the veto algorithm with an overestimate of `K j` has the same law
`emissionLaw (K j) T` (`EpsilonEridani.QFT.Shower.vetoLaw_apply`), so the statements apply to
proposals produced that way as well. For constant kernels, read
in the decrement `T - t`, this is the race of exponential clocks,
`TauCeti.Probability.map_restrict_pi_expMeasure`, whose proof through
`TauCeti.measurePreserving_piSplitAt` the proof of `map_restrict_pi_emissionLaw` follows.

## Main results

* `EpsilonEridani.QFT.Shower.map_iSup_pi_emissionLaw` and
  `EpsilonEridani.QFT.Shower.hasLaw_iSup_emissionLaw`: the largest proposal has the emission law
  of the summed kernel.
* `EpsilonEridani.QFT.Shower.map_restrict_pi_emissionLaw` and
  `EpsilonEridani.QFT.Shower.map_restrict_pi_emissionLaw_eq_withDensity_div`: the law of the
  winning scale on the event that a given channel wins.
* `EpsilonEridani.QFT.Shower.pi_emissionLaw_setOfPred_forall_lt`: the probability that a given
  channel wins.
* `EpsilonEridani.QFT.Shower.ae_exists_forall_lt_pi_emissionLaw`: almost surely there are no
  ties.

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

/-- A kernel continuous below the hard scale and non-negative strictly below it is non-negative
at the hard scale too. -/
private theorem nonneg_of_continuousOn {k : ℝ → ℝ} (hk : ContinuousOn k (Iic T))
    (hk0 : ∀ t < T, 0 ≤ k t) {t : ℝ} (ht : t ≤ T) : 0 ≤ k t := by
  rw [← closure_Iio] at hk
  exact le_on_closure hk0 continuousOn_const hk (by rwa [closure_Iio])

private theorem continuousOn_sum (hK : ∀ j, ContinuousOn (K j) (Iic T)) :
    ContinuousOn (∑ j, K j) (Iic T) := by
  rw [Finset.sum_fn]
  exact continuousOn_finsetSum _ fun j _ => hK j

private theorem sum_nonneg_of_nonneg (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t) :
    ∀ t < T, 0 ≤ (∑ j, K j) t := fun t ht => by
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun j _ => hK0 j t ht

/-- The integral of the summed kernel diverges as the scale falls, as soon as that of one channel
does. -/
private theorem tendsto_integral_sum_atTop [Nonempty ι] (hK : ∀ j, ContinuousOn (K j) (Iic T))
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    Tendsto (fun t => ∫ s in t..T, (∑ j, K j) s) atBot atTop := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine tendsto_atTop_mono' atBot ?_ (hdiv i)
  filter_upwards [eventually_le_atBot T] with t ht
  simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    ((hK j).mono Icc_subset_Iic_self).intervalIntegrable_of_Icc ht]
  exact Finset.single_le_sum (fun j _ => intervalIntegral.integral_nonneg ht fun u hu =>
    nonneg_of_continuousOn (hK j) (hK0 j) hu.2) (Finset.mem_univ i)

/-! ### The largest proposal -/

/-- **Competing channels sample the summed kernel.** If the scales of the channels `j : ι` are
drawn independently from their emission laws `emissionLaw (K j) T`, the largest of them has the
emission law of the summed kernel `∑ j, K j`. -/
theorem map_iSup_pi_emissionLaw [Nonempty ι] (hK : ∀ j, ContinuousOn (K j) (Iic T))
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    (Measure.pi fun j => emissionLaw (K j) T).map (fun x => ⨆ j, x j) =
      emissionLaw (∑ j, K j) T := by
  have _ (j : ι) := isProbabilityMeasure_emissionLaw_of_continuousOn (hK j) (hK0 j) (hdiv j)
  have hmeas : Measurable fun x : ι → ℝ => ⨆ j, x j := Measurable.iSup measurable_pi_apply
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hpre : (fun y : ι → ℝ => ⨆ j, y j) ⁻¹' Iic x = univ.pi fun _ => Iic x := by
    ext y
    simp only [mem_preimage, mem_Iic, Set.mem_pi, mem_univ, true_implies,
      ciSup_le_iff (Set.finite_range y).bddAbove]
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre, Measure.pi_pi,
    emissionLaw_Iic_of_continuousOn (continuousOn_sum hK) (sum_nonneg_of_nonneg hK0)
      (tendsto_integral_sum_atTop hK hK0 hdiv) x,
    Finset.prod_congr rfl fun j _ => emissionLaw_Iic_of_continuousOn (hK j) (hK0 j) (hdiv j) x,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => emissionCDF_nonneg _ _ _]
  simp only [emissionCDF_apply]
  rw [sudakov_sum fun j _ =>
    ((hK j).mono Icc_subset_Iic_self).intervalIntegrable_of_Icc (min_le_right x T)]

/-- **Competing channels sample the summed kernel**, for random scales: if the scales `τ j` of the
channels are independent, with laws `emissionLaw (K j) T`, the largest of them has law
`emissionLaw (∑ j, K j) T`. -/
theorem hasLaw_iSup_emissionLaw [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ι → Ω → ℝ} (hτ : ∀ j, HasLaw (τ j) (emissionLaw (K j) T) P) (hind : iIndepFun τ P)
    (hK : ∀ j, ContinuousOn (K j) (Iic T)) (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    HasLaw (fun ω => ⨆ j, τ j ω) (emissionLaw (∑ j, K j) T) P :=
  HasLaw.comp (Y := fun x : ι → ℝ => ⨆ j, x j) ⟨(Measurable.iSup measurable_pi_apply).aemeasurable,
    map_iSup_pi_emissionLaw hK hK0 hdiv⟩ (hind.hasLaw_pi hτ)

/-! ### The winning channel -/

omit [Fintype ι] in
/-- The event that channel `i` proposes strictly above every other channel. -/
private theorem measurableSet_setOfPred_forall_lt [Countable ι] (i : ι) :
    MeasurableSet {x : ι → ℝ | ∀ j, j ≠ i → x j < x i} := by
  simp only [ofPred_forall]
  exact .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

omit [Fintype ι] in
/-- The section, at a scale `t` of channel `i`, of the event that channel `i` wins at a scale in
`s`, after splitting off the coordinate `i`: every other channel lies below `t`. -/
private theorem preimage_symm_piSplitAt_setOfPred_forall_lt [DecidableEq ι] (i : ι) (s : Set ℝ)
    (t : ℝ) :
    Prod.mk t ⁻¹' ((MeasurableEquiv.piSplitAt i fun _ : ι => ℝ).symm ⁻¹'
        ((fun x : ι → ℝ => x i) ⁻¹' s ∩ {x | ∀ j, j ≠ i → x j < x i})) =
      {_y | t ∈ s} ∩ univ.pi fun _ : {j // j ≠ i} => Iio t := by
  ext y
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Set.mem_pi,
    MeasurableEquiv.piSplitAt_symm_apply_self]
  refine and_congr_right fun _ => ⟨fun h j => ?_, fun h j hj => ?_⟩
  · simpa [j.property] using h j j.property
  · simpa [hj] using h ⟨j, hj⟩

/-- **The law of the winning scale.** On the event that channel `i` proposes strictly above every
other channel, its scale has density `K i t * sudakov (∑ j, K j) t T` on the scales below `T`:
the rate of channel `i` times the probability that no channel at all emits above `t`. -/
theorem map_restrict_pi_emissionLaw (hK : ∀ j, ContinuousOn (K j) (Iic T))
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) (i : ι) :
    ((Measure.pi fun j => emissionLaw (K j) T).restrict {x | ∀ j, j ≠ i → x j < x i}).map
        (fun x => x i) =
      (volume.restrict (Iic T)).withDensity fun t =>
        ENNReal.ofReal (K i t * sudakov (∑ j, K j) t T) := by
  classical
  have _ (j : ι) := isProbabilityMeasure_emissionLaw_of_continuousOn (hK j) (hK0 j) (hdiv j)
  set N := Measure.pi fun j : {j // j ≠ i} => emissionLaw (K j) T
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
    rw [measure_congr Iio_ae_eq_Iic,
      emissionLaw_Iic_of_continuousOn (hK j) (hK0 j) (hdiv j) t, emissionCDF_of_le ht]
  -- Splitting off the coordinate `i` and integrating it out.
  have hW := measurableSet_setOfPred_forall_lt i
  set e := MeasurableEquiv.piSplitAt i fun _ : ι => ℝ
  ext s hs
  have hE := (measurable_pi_apply i hs).inter hW
  have hsec (t : ℝ) : N (Prod.mk t ⁻¹' (e.symm ⁻¹' ((fun x : ι → ℝ => x i) ⁻¹' s ∩
      {x | ∀ j, j ≠ i → x j < x i}))) = s.indicator g t := by
    rw [preimage_symm_piSplitAt_setOfPred_forall_lt]
    by_cases hts : t ∈ s
    · simp [hts, N, g, Measure.pi_pi]
    · simp [hts]
  rw [Measure.map_apply (measurable_pi_apply i) hs,
    Measure.restrict_apply (measurable_pi_apply i hs),
    ← (MeasurePreserving.symm e (TauCeti.measurePreserving_piSplitAt _ i)).measure_preimage
      hE.nullMeasurableSet,
    Measure.prod_apply (e.symm.measurable hE)]
  refine (lintegral_congr fun t => hsec t).trans ?_
  have hf : AEMeasurable (fun t => ENNReal.ofReal (K i t * sudakov (K i) t T))
      (volume.restrict (Iic T)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((hK i).aemeasurable measurableSet_Iic).mul
      ((continuousOn_sudakov_of_continuousOn (hK i)).aemeasurable measurableSet_Iic))
  rw [lintegral_indicator hs, ← withDensity_apply _ hs, emissionLaw_def,
    ← withDensity_mul₀ hf hg.aemeasurable]
  congr 1
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun t ht => ?_)
  dsimp only
  rw [Pi.mul_apply, hgT t ht, ← ENNReal.ofReal_mul' (Finset.prod_nonneg fun j _ =>
      (sudakov_pos _ _ _).le),
    sudakov_sum fun j _ => ((hK j).mono Icc_subset_Iic_self).intervalIntegrable_of_Icc ht,
    Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_assoc]

/-- **The winning channel, given the scale.** On the event that channel `i` proposes strictly above
every other channel, its scale has law `emissionLaw (∑ j, K j) T` with density
`K i t / ∑ j, K j t`: the first emission is drawn from the summed kernel, and given that it happens
at the scale `t`, it is in channel `i` with probability `K i t / ∑ j, K j t`. -/
theorem map_restrict_pi_emissionLaw_eq_withDensity_div
    (hK : ∀ j, ContinuousOn (K j) (Iic T)) (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) (i : ι) :
    ((Measure.pi fun j => emissionLaw (K j) T).restrict {x | ∀ j, j ≠ i → x j < x i}).map
        (fun x => x i) =
      (emissionLaw (∑ j, K j) T).withDensity fun t =>
        ENNReal.ofReal (K i t / ∑ j, K j t) := by
  have hKs := continuousOn_sum hK
  have hf : AEMeasurable (fun t => ENNReal.ofReal ((∑ j, K j) t * sudakov (∑ j, K j) t T))
      (volume.restrict (Iic T)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hKs.aemeasurable measurableSet_Iic).mul
      ((continuousOn_sudakov_of_continuousOn hKs).aemeasurable measurableSet_Iic))
  have hg : AEMeasurable (fun t => ENNReal.ofReal (K i t / ∑ j, K j t))
      (volume.restrict (Iic T)) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable
      (((hK i).aemeasurable measurableSet_Iic).div ?_)
    rw [← Finset.sum_fn]
    exact hKs.aemeasurable measurableSet_Iic
  rw [map_restrict_pi_emissionLaw hK hK0 hdiv i, emissionLaw_def, ← withDensity_mul₀ hf hg]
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

/-- **The probability that a channel wins.** Channel `i` proposes strictly above every other channel
with probability `∫ K i t * sudakov (∑ j, K j) t T` over the scales `t` below `T`. -/
theorem pi_emissionLaw_setOfPred_forall_lt (hK : ∀ j, ContinuousOn (K j) (Iic T))
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) (i : ι) :
    Measure.pi (fun j => emissionLaw (K j) T) {x | ∀ j, j ≠ i → x j < x i} =
      ∫⁻ t in Iic T, ENNReal.ofReal (K i t * sudakov (∑ j, K j) t T) := by
  have h := congrArg (· univ) (map_restrict_pi_emissionLaw hK hK0 hdiv i)
  simpa only [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h

/-- **Competing channels have no ties.** Almost surely, among independent scales drawn from the
emission laws of the channels, exactly one channel proposes strictly above all the others. -/
theorem ae_exists_forall_lt_pi_emissionLaw [Nonempty ι] (hK : ∀ j, ContinuousOn (K j) (Iic T))
    (hK0 : ∀ j, ∀ t < T, 0 ≤ K j t)
    (hdiv : ∀ j, Tendsto (fun t => ∫ s in t..T, K j s) atBot atTop) :
    ∀ᵐ x ∂Measure.pi (fun j => emissionLaw (K j) T), ∃ i, ∀ j, j ≠ i → x j < x i := by
  classical
  have _ (j : ι) := isProbabilityMeasure_emissionLaw_of_continuousOn (hK j) (hK0 j) (hdiv j)
  have hKs := continuousOn_sum hK
  have := isProbabilityMeasure_emissionLaw_of_continuousOn hKs (sum_nonneg_of_nonneg hK0)
    (tendsto_integral_sum_atTop hK hK0 hdiv)
  set W : ι → Set (ι → ℝ) := fun i => {x | ∀ j, j ≠ i → x j < x i}
  have hdisj : Pairwise fun i k => Disjoint (W i) (W k) := fun i k hik =>
    disjoint_left.2 fun _ hi hk => lt_asymm (hi k hik.symm) (hk i hik)
  -- The winning probabilities add up to the total mass of the summed kernel's emission law.
  have hunion : Measure.pi (fun j => emissionLaw (K j) T) (⋃ i, W i) = 1 := by
    rw [measure_iUnion hdisj measurableSet_setOfPred_forall_lt, tsum_fintype]
    simp only [W, pi_emissionLaw_setOfPred_forall_lt hK hK0 hdiv]
    rw [← lintegral_finsetSum' (f := fun i t => ENNReal.ofReal (K i t * sudakov (∑ j, K j) t T))
        _ fun i _ => ENNReal.measurable_ofReal.comp_aemeasurable
        (((hK i).aemeasurable measurableSet_Iic).mul
          ((continuousOn_sudakov_of_continuousOn hKs).aemeasurable measurableSet_Iic)),
      ← measure_univ (μ := emissionLaw (∑ j, K j) T), emissionLaw_apply MeasurableSet.univ,
      univ_inter]
    refine setLIntegral_congr_fun_ae measurableSet_Iic (Eventually.of_forall fun t ht => ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (nonneg_of_continuousOn (hK j) (hK0 j) ht) (sudakov_pos _ _ _).le,
      ← Finset.sum_mul, Finset.sum_apply]
  rw [ae_iff]
  have hcompl : {x : ι → ℝ | ¬∃ i, ∀ j, j ≠ i → x j < x i} = (⋃ i, W i)ᶜ := by
    ext x
    simp [W]
  rw [hcompl, prob_compl_eq_zero_iff (.iUnion measurableSet_setOfPred_forall_lt)]
  exact hunion

end Shower

end QFT

end EpsilonEridani
