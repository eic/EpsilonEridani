/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Probability.PointProcess.LastOccurrence
public import EpsilonEridani.QFT.Shower.Veto
public import TauCeti.Probability.PointProcess.Poisson.Construction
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
which `N` has a point, `(N ω).lastOccurrence T`. This is the supremum of the scales `t` with at
least one emission in `(t, T]`, and it is `⊥` when nothing is emitted at all. Then, for a
non-negative rate integrable between each scale below `T` and `T`:

* the probability of no emission in `(x, T]` is `sudakov K x T`
  (`measure_apply_Ioc_eq_zero_eq_sudakov`), and this is also the probability that the first emission
  is below `x` (`measure_lastOccurrence_lt`);
* on the scales, the law of the first emission is `emissionLaw K T`, whose density is
  `K t * sudakov K t T` (`comap_map_lastOccurrence`). The mass that `emissionLaw K T` may lack is
  the probability that there is no emission;
* if the integrated rate diverges as the scale falls, there is almost surely an emission, and the
  first emission scale is a real random variable with law `emissionLaw K T`
  (`hasLaw_toReal_lastOccurrence`).

No continuity of the rate is assumed. An emission process below `T` restricts to one below any
lower scale (`restrict_emissionIntensity_Iic`), so the statements apply to the first emission below
each scale of a single process. As the hard scale varies the laws form the kernel
`thinnedKernel K K` (`thinnedKernel_self_eq_map_poissonLaw`), the proposal step of the veto
algorithm, which is a Markov kernel when the integrated rate diverges
(`isMarkovKernel_thinnedKernel_self`).

## Main definitions

* `EpsilonEridani.QFT.Shower.emissionIntensity`: the intensity of the emission process.

## Main results

* `EpsilonEridani.QFT.Shower.measure_apply_Ioc_eq_zero_eq_sudakov`: the Sudakov factor is the
  no-emission probability.
* `EpsilonEridani.QFT.Shower.comap_map_lastOccurrence` and
  `EpsilonEridani.QFT.Shower.hasLaw_toReal_lastOccurrence`: the Sudakov emission law is the law of
  the first emission scale.
* `EpsilonEridani.QFT.Shower.hasLaw_sub_toReal_lastOccurrence_const`: at a constant rate the
  decrement to the first emission is exponential.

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

/-- The mean number of emissions in a measurable set of scales is the integral of the rate over
the part of the set below the hard scale. -/
theorem emissionIntensity_apply {s : Set ℝ} (hs : MeasurableSet s) :
    emissionIntensity K T s = ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (K t) := by
  rw [emissionIntensity_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The emission intensity below `T`, restricted to the scales below a lower scale `S`, is the
emission intensity below `S`. With `TauCeti.Probability.IsPoissonRandomMeasure.restrict`, an
emission process below `T` is one below `S` once its emissions above `S` are dropped. -/
theorem restrict_emissionIntensity_Iic {S : ℝ} (hS : S ≤ T) :
    (emissionIntensity K T).restrict (Iic S) = emissionIntensity K S := by
  rw [emissionIntensity_def, restrict_withDensity measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic, inf_eq_left.2 hS,
    emissionIntensity_def]

/-- A rate non-negative below the hard scale is almost everywhere non-negative between a scale and
the hard scale, where its value at the hard scale is not constrained. -/
private theorem ae_nonneg_restrict_Ioc (hK0 : ∀ t < T, 0 ≤ K t) (x : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioc x T)] K := by
  rw [← restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hK0 t ht.2

/-- The mean number of emissions between a scale `x` and the hard scale is the integral of the
rate, for a rate non-negative below the hard scale and integrable between the two. -/
theorem emissionIntensity_Ioc (hK0 : ∀ t < T, 0 ≤ K t) (hK : IntervalIntegrable K volume x T)
    (hx : x ≤ T) : emissionIntensity K T (Ioc x T) = ENNReal.ofReal (∫ t in x..T, K t) := by
  rw [emissionIntensity_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Iic_self,
    intervalIntegral.integral_of_le hx,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hK)
      (ae_nonneg_restrict_Ioc hK0 x)]

/-- The exponential of minus the mean number of emissions above `x` is the Sudakov factor. -/
private theorem expNeg_emissionIntensity_Ioc (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : IntervalIntegrable K volume x T) (hx : x ≤ T) :
    (ENNReal.expNeg (emissionIntensity K T (Ioc x T)) : ℝ≥0∞) =
      ENNReal.ofReal (sudakov K x T) := by
  have hnn : 0 ≤ ∫ t in x..T, K t := by
    rw [intervalIntegral.integral_of_le hx]
    exact integral_nonneg_of_ae (ae_nonneg_restrict_Ioc hK0 x)
  rw [emissionIntensity_Ioc hK0 hK hx, ENNReal.coe_expNeg_ofReal hnn, sudakov]

/-! ### The first emission -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ}

/-- **The Sudakov factor is the probability of no emission.** For an emission process with rate `K`
below the hard scale `T`, the probability that nothing is emitted in `(x, T]` is
`sudakov K x T`. -/
theorem measure_apply_Ioc_eq_zero_eq_sudakov (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : IntervalIntegrable K volume x T) (hx : x ≤ T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    P {ω | N ω (Ioc x T) = 0} = ENNReal.ofReal (sudakov K x T) := by
  rw [h.measure_apply_eq_zero_eq_expNeg measurableSet_Ioc, expNeg_emissionIntensity_Ioc hK0 hK hx]

/-- The distribution function of the first emission scale is `emissionCDF`: the Sudakov factor
below the hard scale, and `1` above it. The event includes that of no emission at all. -/
theorem measure_lastOccurrence_le (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) (x : ℝ) :
    P {ω | (N ω).lastOccurrence T ≤ x} = ENNReal.ofReal (emissionCDF K T x) := by
  rw [h.measure_lastOccurrence_le]
  rcases le_total x T with hx | hx
  · rw [expNeg_emissionIntensity_Ioc hK0 (hK x hx) hx, emissionCDF_of_le hx]
  · simp [Ioc_eq_empty_of_le hx, emissionCDF_of_ge hx]

/-- **The first emission is below `x` with probability `sudakov K x T`.** The event includes that
of no emission at all. -/
theorem measure_lastOccurrence_lt (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) (hx : x ≤ T) :
    P {ω | (N ω).lastOccurrence T < x} = ENNReal.ofReal (sudakov K x T) := by
  refine le_antisymm ?_ ?_
  · rw [← emissionCDF_of_le hx, ← measure_lastOccurrence_le hK0 hK h]
    exact measure_mono (ofPred_subset_ofPred.2 fun ω hω => hω.le)
  · -- The Sudakov factor is continuous, and each lower scale `t < x` gives a lower bound.
    have hc : Tendsto (fun t => ENNReal.ofReal (sudakov K t T)) (𝓝[<] x)
        (𝓝 (ENNReal.ofReal (sudakov K x T))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuousOn_sudakov hK x hx).mono_left
        (nhdsWithin_mono x fun t ht => (le_of_lt ht).trans hx))
    refine le_of_tendsto hc (eventually_mem_nhdsWithin.mono fun t (ht : t < x) => ?_)
    rw [← emissionCDF_of_le (ht.le.trans hx), ← measure_lastOccurrence_le hK0 hK h]
    exact measure_mono (ofPred_subset_ofPred.2 fun ω hω => hω.trans_lt (EReal.coe_lt_coe_iff.2 ht))

/-- **The Sudakov emission law is the law of the first emission scale**, on the scales. The
integrated rate need not diverge as the scale falls: when it converges there is a positive
probability of no emission, which the law of `lastOccurrence` carries at `⊥`, and `emissionLaw K T`
is defective by that amount. -/
theorem comap_map_lastOccurrence (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    (P.map fun ω => (N ω).lastOccurrence T).comap ((↑) : ℝ → EReal) = emissionLaw K T := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun ω => (N ω).lastOccurrence T :=
    (measurable_lastOccurrence T).comp h.measurable
  refine ext_of_Ioc _ _ fun a b hab => ?_
  have hset : (fun ω => (N ω).lastOccurrence T) ⁻¹' Ioc (a : EReal) b =
      {ω | (N ω).lastOccurrence T ≤ b} \ {ω | (N ω).lastOccurrence T ≤ a} := by
    ext ω
    simp [and_comm]
  rw [EReal.measurableEmbedding_coe.comap_apply, EReal.image_coe_Ioc,
    Measure.map_apply hm measurableSet_Ioc, hset,
    measure_sdiff (ofPred_subset_ofPred.2 fun ω hω => hω.trans (EReal.coe_le_coe_iff.2 hab.le))
      (measurableSet_le hm measurable_const).nullMeasurableSet (measure_ne_top _ _),
    measure_lastOccurrence_le hK0 hK h, measure_lastOccurrence_le hK0 hK h,
    emissionLaw_Ioc hK0 hK hab.le, ENNReal.ofReal_sub _ (emissionCDF_nonneg K T a)]

/-- There is almost surely an emission when the integrated rate diverges as the scale falls. -/
theorem ae_lastOccurrence_ne_bot (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    ∀ᵐ ω ∂P, (N ω).lastOccurrence T ≠ ⊥ := by
  have hlim : Tendsto (fun t => ENNReal.ofReal (sudakov K t T)) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_sudakov_atBot hdiv)
  simp only [ae_iff, not_not]
  refine le_antisymm (ge_of_tendsto hlim ((eventually_le_atBot T).mono fun t ht => ?_)) zero_le
  rw [← emissionCDF_of_le ht, ← measure_lastOccurrence_le hK0 hK h]
  exact measure_mono (ofPred_subset_ofPred.2 fun ω hω => hω.trans_le bot_le)

/-- **The first emission scale has the Sudakov emission law.** When the integrated rate diverges as
the scale falls, the first emission of the emission process with rate `K` below the hard scale `T`
is a real scale almost surely, with density `K t * sudakov K t T` below `T`. The value `0` that
`EReal.toReal` gives to `⊥` is taken with probability zero. -/
theorem hasLaw_toReal_lastOccurrence (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop)
    (h : IsPoissonRandomMeasure P N (emissionIntensity K T)) :
    HasLaw (fun ω => ((N ω).lastOccurrence T).toReal) (emissionLaw K T) P := by
  have hm : Measurable fun ω => (N ω).lastOccurrence T :=
    (measurable_lastOccurrence T).comp h.measurable
  refine ⟨hm.ereal_toReal.aemeasurable, ?_⟩
  ext s hs
  rw [← comap_map_lastOccurrence hK0 hK h, EReal.measurableEmbedding_coe.comap_apply,
    Measure.map_apply hm.ereal_toReal hs,
    Measure.map_apply hm (EReal.measurableEmbedding_coe.measurableSet_image.2 hs)]
  refine measure_congr ((ae_lastOccurrence_ne_bot hK0 hK hdiv h).mono fun ω hω => ?_)
  have hcoe := EReal.coe_toReal (lastOccurrence_ne_top (N ω) T) hω
  exact ⟨fun hs => ⟨_, hs, hcoe⟩, fun ⟨t, ht, hts⟩ => by simpa [← hts] using ht⟩

/-! ### The kernel of the first emission -/

/-- `emissionLaw K T` is a probability measure for a rate non-negative below the hard scale and
integrable between each scale below it and the hard scale, whose integral diverges as the scale
falls. -/
theorem isProbabilityMeasure_emissionLaw_of_intervalIntegrable (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsProbabilityMeasure (emissionLaw K T) :=
  (hasLaw_toReal_lastOccurrence hK0 hK hdiv
    (isPoissonRandomMeasure_poissonLaw (emissionIntensity K T))).isProbabilityMeasure_iff.1
      inferInstance

/-- **The kernel from the hard scale to the first emission scale.** For a locally integrable rate
whose integral diverges as the scale falls, the value at `T` of `thinnedKernel K K` is the law of
the first emission scale of the emission process below `T`, realised on Tau Ceti's sampling law of
that process. -/
theorem thinnedKernel_self_eq_map_poissonLaw (hKm : Measurable K)
    (hKi : ∀ a b, IntervalIntegrable K volume a b) (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    thinnedKernel K K T =
      (emissionIntensity K T).poissonLaw.map fun μ => (μ.lastOccurrence T).toReal := by
  rw [thinnedKernel_self hKm hKi]
  exact (hasLaw_toReal_lastOccurrence hK0 (fun t _ => hKi t T) hdiv
    (isPoissonRandomMeasure_poissonLaw (emissionIntensity K T))).map_eq.symm

/-- The kernel from the hard scale to the first emission scale is a Markov kernel, for a
non-negative locally integrable rate whose integral diverges as the scale falls. Divergence of the
integral up to one scale `T` is enough. -/
theorem isMarkovKernel_thinnedKernel_self (hKm : Measurable K)
    (hKi : ∀ a b, IntervalIntegrable K volume a b) (hK0 : ∀ t, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsMarkovKernel (thinnedKernel K K) := by
  refine ⟨fun S => ?_⟩
  rw [thinnedKernel_self hKm hKi]
  exact isProbabilityMeasure_emissionLaw_of_intervalIntegrable (fun t _ => hK0 t)
    (fun t _ => hKi t S)
    (tendsto_integral_atBot_atTop_of_intervalIntegrable (fun t _ => hKi t T) (hKi T S) hdiv)

/-! ### The constant rate -/

/-- **At a constant rate the decrement to the first emission is exponential.** For the homogeneous
emission process of rate `r > 0` below the hard scale `T`, the distance from `T` down to the first
emission scale has the exponential law of rate `r`. -/
theorem hasLaw_sub_toReal_lastOccurrence_const {r : ℝ} (hr : 0 < r)
    (h : IsPoissonRandomMeasure P N (emissionIntensity (fun _ => r) T)) :
    HasLaw (fun ω => T - ((N ω).lastOccurrence T).toReal) (expMeasure r) P := by
  have hdiv : Tendsto (fun t => ∫ _ in t..T, r) atBot atTop := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    exact (tendsto_atTop_add_const_left _ T tendsto_neg_atBot_atTop).atTop_mul_const hr
  have hlaw := hasLaw_toReal_lastOccurrence (fun _ _ => hr.le)
    (fun _ _ => intervalIntegrable_const) hdiv h
  refine ⟨hlaw.aemeasurable.const_sub T, ?_⟩
  have hsub : Measurable fun t : ℝ => T - t := by fun_prop
  rw [← Function.comp_def (fun t => T - t), ← hsub.aemeasurable.map_map_of_aemeasurable
    hlaw.aemeasurable, hlaw.map_eq, emissionLaw_const hr, Measure.map_map hsub hsub]
  simp

end Shower

end QFT

end EpsilonEridani
