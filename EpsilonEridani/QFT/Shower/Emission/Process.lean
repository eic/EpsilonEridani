/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Probability.PointProcess.Poisson.LastOccurrenceTime
public import EpsilonEridani.QFT.Shower.Emission.Scale
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The emission process and its first emission

A parton shower emits at random scales below a hard scale `T`, at the rate `K t` per unit scale.
Its idealisation is the inhomogeneous Poisson process on `(-∞, T]` with intensity `K`: the number
of emissions in a set of scales is a Poisson variable whose mean is the integral of `K` over the
set, and the numbers in disjoint sets are independent. This file proves that the Sudakov factor is
a probability of this process, and that the Sudakov emission law is the law of its first emission.

`emissionIntensity K T` is the measure with density `K` on the scales below `T`, and an emission
process is a random measure `N` with
`TauCeti.Probability.IsPoissonRandomMeasure P N (emissionIntensity K T)`. One exists for every
rate, since the intensity is σ-finite: Tau Ceti's `MeasureTheory.Measure.poissonLaw`.

The shower evolves downward from the hard scale, so its *first* emission is the *largest* scale at
which `N` has a point, `(N ω).lastOccurrenceTime T`. This is the supremum of the scales `t` with at
least one emission in `(t, T]`, and it is `⊥` when nothing is emitted at all. Then, for a
non-negative rate integrable between each scale below `T` and `T`:

* the probability of no emission in `(x, T]` is `sudakov K x T`
  (`measure_apply_Ioc_eq_zero_eq_sudakov`), and this is also the probability that the first emission
  is below `x` (`measure_lastOccurrenceTime_lt`);
* on the scales, the law of the first emission is `emissionLaw K T`, whose density is
  `K t * sudakov K t T` (`comap_map_lastOccurrenceTime`). The mass that `emissionLaw K T` may lack
  is the probability that there is no emission (`measure_lastOccurrenceTime_eq_bot`);
* if the integrated rate diverges as the scale falls, there is almost surely an emission, and the
  first emission scale is a real random variable with law `emissionLaw K T`
  (`hasLaw_toReal_lastOccurrenceTime`).

No continuity of the rate is assumed. An emission process below `T` restricts to one below any
lower scale (`restrict_emissionIntensity_Iic`), so the statements apply to the first emission below
each scale of a single process.

That these laws form the kernel of the proposal step of the veto algorithm as the hard scale varies
is proved in `EpsilonEridani.QFT.Shower.Emission.Kernel`.

## Main definitions

* `EpsilonEridani.QFT.Shower.emissionIntensity`: the intensity of the emission process.

## Main results

* `EpsilonEridani.QFT.Shower.measure_apply_Ioc_eq_zero_eq_sudakov`: the Sudakov factor is the
  no-emission probability.
* `EpsilonEridani.QFT.Shower.comap_map_lastOccurrenceTime` and
  `EpsilonEridani.QFT.Shower.hasLaw_toReal_lastOccurrenceTime`: the Sudakov emission law is the law
  of the first emission scale.
* `EpsilonEridani.QFT.Shower.measure_lastOccurrenceTime_eq_bot`: the mass missing from the Sudakov
  emission law is the probability of no emission.
* `EpsilonEridani.QFT.Shower.hasLaw_const_sub_toReal_lastOccurrenceTime_const`: at a constant rate
  the decrement to the first emission is exponential.

## References

* A. Buckley et al., *General-purpose event generators for LHC physics*, Phys. Rep. 504 (2011)
  145, §3, for the Sudakov factor as a no-emission probability.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018.
-/

public section

open MeasureTheory Measure Set Filter Topology ProbabilityTheory

open TauCeti.Probability (IsPoissonRandomMeasure)

open scoped ENNReal

namespace EpsilonEridani

namespace QFT

namespace Shower

variable {K : ℝ → ℝ} {T x : ℝ}

/-! ### The intensity -/

/-- The intensity of the emission process with rate `K` below the hard scale `T`: the measure with
density `K` against Lebesgue measure on the scales below `T`. A negative rate counts as zero. -/
noncomputable def emissionIntensity (K : ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal (K t)

/-- `emissionIntensity` unfolded, for use with the `withDensity` API. -/
theorem emissionIntensity_def (K : ℝ → ℝ) (T : ℝ) :
    emissionIntensity K T =
      (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal (K t) :=
  (rfl)

/-- The emission intensity is σ-finite for every rate, so that an emission process exists. -/
instance (K : ℝ → ℝ) (T : ℝ) : SigmaFinite (emissionIntensity K T) := by
  rw [emissionIntensity_def]
  infer_instance

/-- The emission intensity gives no mass to a single scale, since it has a density against Lebesgue
measure. -/
instance (K : ℝ → ℝ) (T : ℝ) : NullSingletonClass (emissionIntensity K T) := by
  rw [emissionIntensity_def]
  infer_instance

/-- The mean number of emissions in a measurable set of scales is the integral of the rate over
the part of the set below the hard scale. -/
theorem emissionIntensity_apply {s : Set ℝ} (hs : MeasurableSet s) :
    emissionIntensity K T s = ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (K t) := by
  rw [emissionIntensity_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The emission intensity below `T`, restricted to the scales below a lower scale `S`, is the
emission intensity below `S`. With `TauCeti.Probability.IsPoissonRandomMeasure.restrict`, an
emission process below `T` is one below `S` once its emissions above `S` are dropped. -/
@[simp]
theorem restrict_emissionIntensity_Iic {S : ℝ} (hS : S ≤ T) :
    (emissionIntensity K T).restrict (Iic S) = emissionIntensity K S := by
  rw [emissionIntensity_def, restrict_withDensity measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic, inf_eq_left.2 hS,
    emissionIntensity_def]

/-- The mean number of emissions between a scale `x` and the hard scale is the integral of the
rate, for a rate almost everywhere non-negative and integrable between the two. -/
theorem emissionIntensity_Ioc (hK0 : 0 ≤ᵐ[volume.restrict (Ioc x T)] K)
    (hK : IntervalIntegrable K volume x T) (hx : x ≤ T) :
    emissionIntensity K T (Ioc x T) = ENNReal.ofReal (∫ t in x..T, K t) := by
  rw [emissionIntensity_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Iic_self,
    intervalIntegral.integral_of_le hx,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hK)
      hK0]

/-- The mean number of emissions below the hard scale is infinite when the integrated rate diverges
as the scale falls. -/
theorem emissionIntensity_Iic_eq_top (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    emissionIntensity K T (Iic T) = ∞ :=
  tendsto_nhds_unique (tendsto_measure_Ioc_atBot _ T)
    ((ENNReal.tendsto_ofReal_nhds_top.2 hdiv).congr' ((eventually_le_atBot T).mono fun _ ht =>
      (emissionIntensity_Ioc (ae_nonneg_restrict_Ioc fun s hs => hK0 s hs.2)
        (intervalIntegrable_of_tendsto_integral_atBot_atTop hdiv ht) ht).symm))

/-- The exponential of minus the mean number of emissions above `x` is the Sudakov factor. -/
private theorem expNeg_emissionIntensity_Ioc (hK0 : 0 ≤ᵐ[volume.restrict (Ioc x T)] K)
    (hK : IntervalIntegrable K volume x T) (hx : x ≤ T) :
    (ENNReal.expNeg (emissionIntensity K T (Ioc x T)) : ℝ≥0∞) =
      ENNReal.ofReal (sudakov K x T) := by
  have hnn : 0 ≤ ∫ t in x..T, K t := by
    rw [intervalIntegral.integral_of_le hx]
    exact integral_nonneg_of_ae hK0
  rw [emissionIntensity_Ioc hK0 hK hx, ENNReal.coe_expNeg_ofReal hnn, sudakov]

/-! ### The first emission -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ}

/-- **The Sudakov factor is the probability of no emission.** For an emission process with rate `K`
below the hard scale `T`, the probability that nothing is emitted in `(x, T]` is
`sudakov K x T`. Only the rate in `(x, T]` enters. -/
theorem measure_apply_Ioc_eq_zero_eq_sudakov (hK0 : 0 ≤ᵐ[volume.restrict (Ioc x T)] K)
    (hK : IntervalIntegrable K volume x T) (hx : x ≤ T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    P {ω | N ω (Ioc x T) = 0} = ENNReal.ofReal (sudakov K x T) := by
  rw [h.measure_apply_eq_zero_eq_expNeg measurableSet_Ioc, expNeg_emissionIntensity_Ioc hK0 hK hx]

/-- The distribution function of the first emission scale is `emissionCDF`: the Sudakov factor
below the hard scale, and `1` above it. The event includes that of no emission at all. Only the
rate in `(x, T]` enters. -/
theorem measure_lastOccurrenceTime_le (hK0 : 0 ≤ᵐ[volume.restrict (Ioc x T)] K)
    (hK : IntervalIntegrable K volume (min x T) T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    P {ω | (N ω).lastOccurrenceTime T ≤ x} = ENNReal.ofReal (emissionCDF K T x) := by
  rw [h.measure_lastOccurrenceTime_le]
  rcases le_total x T with hx | hx
  · rw [min_eq_left hx] at hK
    rw [expNeg_emissionIntensity_Ioc hK0 hK hx, emissionCDF_of_le hx]
  · simp [Ioc_eq_empty_of_le hx, emissionCDF_of_ge hx]

/-- **The first emission is below `x` with probability `sudakov K x T`.** The event includes that
of no emission at all. Only the rate in `(a, T]`, for some scale `a` below `x`, enters, and its sign
only in `(x, T]`. -/
theorem measure_lastOccurrenceTime_lt {a : ℝ} (hax : a < x) (hx : x ≤ T)
    (hK0 : 0 ≤ᵐ[volume.restrict (Ioc x T)] K) (hK : IntervalIntegrable K volume a T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    P {ω | (N ω).lastOccurrenceTime T < x} = ENNReal.ofReal (sudakov K x T) := by
  have haT := hax.le.trans hx
  have hfin : emissionIntensity K T (Ioc a T) ≠ ∞ := by
    rw [emissionIntensity_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Iic_self]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le haT).1 hK).lintegral_lt_top.ne
  rw [h.measure_lastOccurrenceTime_lt hax hfin, ← measure_congr Ioc_ae_eq_Icc]
  exact expNeg_emissionIntensity_Ioc hK0
    (hK.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hax.le hx) right_mem_uIcc)) hx

/-- **The Sudakov emission law is the law of the first emission scale**, on the scales. The
integrated rate need not diverge as the scale falls: when it converges there is a positive
probability of no emission, which the law of `lastOccurrenceTime` carries at `⊥`, and
`emissionLaw K T` is defective by that amount (`measure_lastOccurrenceTime_eq_bot`). -/
theorem comap_map_lastOccurrenceTime (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    (P.map fun ω => (N ω).lastOccurrenceTime T).comap ((↑) : ℝ → EReal) = emissionLaw K T := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun ω => (N ω).lastOccurrenceTime T :=
    (measurable_lastOccurrenceTime T).comp h.measurable
  have hle (x : ℝ) := measure_lastOccurrenceTime_le (x := x)
    (ae_nonneg_restrict_Ioc fun t ht => hK0 t ht.2) (hK _ (min_le_right x T)) h
  refine ext_of_Ioc _ _ fun a b hab => ?_
  have hset : (fun ω => (N ω).lastOccurrenceTime T) ⁻¹' Ioc (a : EReal) b =
      {ω | (N ω).lastOccurrenceTime T ≤ b} \ {ω | (N ω).lastOccurrenceTime T ≤ a} := by
    ext ω
    simp [and_comm]
  rw [EReal.measurableEmbedding_coe.comap_apply, EReal.image_coe_Ioc,
    Measure.map_apply hm measurableSet_Ioc, hset,
    measure_sdiff (ofPred_subset_ofPred.2 fun ω hω => hω.trans (EReal.coe_le_coe_iff.2 hab.le))
      (measurableSet_le hm measurable_const).nullMeasurableSet (measure_ne_top _ _),
    hle, hle, emissionLaw_Ioc hab.le
      (ae_nonneg_restrict_Ioc fun t ht => hK0 t (ht.2.trans_le (min_le_right b T)))
      (hK _ (min_le_right a T)), ENNReal.ofReal_sub _ (emissionCDF_nonneg K T a)]

/-- **The mass missing from the Sudakov emission law is the probability of no emission.** This is
zero when the integrated rate diverges as the scale falls (`ae_lastOccurrenceTime_ne_bot`). -/
theorem measure_lastOccurrenceTime_eq_bot (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    P {ω | (N ω).lastOccurrenceTime T = ⊥} = 1 - emissionLaw K T univ := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun ω => (N ω).lastOccurrenceTime T :=
    (measurable_lastOccurrenceTime T).comp h.measurable
  have hset : {ω | (N ω).lastOccurrenceTime T = ⊥} =
      ((fun ω => (N ω).lastOccurrenceTime T) ⁻¹' range ((↑) : ℝ → EReal))ᶜ := by
    ext ω
    simp [EReal.range_coe]
  rw [hset, prob_compl_eq_one_sub (hm EReal.measurableEmbedding_coe.measurableSet_range),
    ← comap_map_lastOccurrenceTime hK0 hK h, EReal.measurableEmbedding_coe.comap_apply, image_univ,
    Measure.map_apply hm EReal.measurableEmbedding_coe.measurableSet_range]

/-- There is almost surely an emission when the integrated rate diverges as the scale falls. -/
theorem ae_lastOccurrenceTime_ne_bot (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    ∀ᵐ ω ∂P, (N ω).lastOccurrenceTime T ≠ ⊥ :=
  (h.ae_lastOccurrenceTime_ne_bot_iff T).2 (emissionIntensity_Iic_eq_top hK0 hdiv)

/-- **The first emission scale has the Sudakov emission law.** When the integrated rate diverges as
the scale falls, the first emission of the emission process with rate `K` below the hard scale `T`
is a real scale almost surely, with density `K t * sudakov K t T` below `T`. The value `0` that
`EReal.toReal` gives to `⊥` is taken with probability zero. -/
theorem hasLaw_toReal_lastOccurrenceTime (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    HasLaw (fun ω => ((N ω).lastOccurrenceTime T).toReal) (emissionLaw K T) P := by
  have hK := fun t (ht : t ≤ T) => intervalIntegrable_of_tendsto_integral_atBot_atTop hdiv ht
  have hm : Measurable fun ω => (N ω).lastOccurrenceTime T :=
    (measurable_lastOccurrenceTime T).comp h.measurable
  refine ⟨hm.ereal_toReal.aemeasurable, ?_⟩
  ext s hs
  rw [← comap_map_lastOccurrenceTime hK0 hK h, EReal.measurableEmbedding_coe.comap_apply,
    Measure.map_apply hm.ereal_toReal hs,
    Measure.map_apply hm (EReal.measurableEmbedding_coe.measurableSet_image.2 hs)]
  refine measure_congr ((ae_lastOccurrenceTime_ne_bot hK0 hdiv h).mono fun ω hω => ?_)
  have hcoe := EReal.coe_toReal (lastOccurrenceTime_ne_top (N ω) T) hω
  exact ⟨fun hs => ⟨_, hs, hcoe⟩, fun ⟨t, ht, hts⟩ => by simpa [← hts] using ht⟩

/-! ### The constant rate -/

/-- **At a constant rate the decrement to the first emission is exponential.** For the homogeneous
emission process of rate `r > 0` below the hard scale `T`, the distance from `T` down to the first
emission scale has the exponential law of rate `r`. -/
theorem hasLaw_const_sub_toReal_lastOccurrenceTime_const {r : ℝ} (hr : 0 < r)
    (h : IsPoissonRandomMeasure P N (emissionIntensity (fun _ => r) T)) :
    HasLaw (fun ω => T - ((N ω).lastOccurrenceTime T).toReal) (expMeasure r) P := by
  have hlaw := hasLaw_toReal_lastOccurrenceTime (fun _ _ => hr.le)
    (tendsto_integral_const_atBot_atTop hr T) h
  refine ⟨hlaw.aemeasurable.const_sub T, ?_⟩
  have hsub : Measurable fun t : ℝ => T - t := by fun_prop
  rw [← Function.comp_def (fun t => T - t), ← hsub.aemeasurable.map_map_of_aemeasurable
    hlaw.aemeasurable, hlaw.map_eq, emissionLaw_const hr, Measure.map_map hsub hsub]
  simp

end Shower

end QFT

end EpsilonEridani
