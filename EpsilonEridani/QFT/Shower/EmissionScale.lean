/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import EpsilonEridani.Mathematics.Calculus.Primitive
public import EpsilonEridani.Mathematics.Probability.InverseTransform
public import EpsilonEridani.QFT.Shower.Sudakov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# The Sudakov emission law and its scale sampler

The measure whose density at the scale `t` is the emission rate `K t` times the Sudakov factor
`sudakov K t T`, and the theorem that one uniform variate sampled through the inverse of the
Sudakov factor draws from it. This is the scale-sampling step of a parton shower, stated as a
law on the scales.

`emissionLaw K T` is that measure, defined as a density against Lebesgue measure on the scales
below the hard scale `T` (it has no mass above `T`). Its distribution function is
`emissionCDF K T`, the Sudakov factor below `T` and `1` above it, so that

`emissionLaw K T (Iic x) = ENNReal.ofReal (sudakov K x T)` for `x ≤ T`.

This is an improper fundamental theorem of calculus: the density is the derivative in the lower
limit of the Sudakov factor, whose limit at `-∞` is `0`. Without that limit the same computation
gives `sudakov K x T - L` for the limit `L` (`emissionLaw_Iic_of_tendsto`), and the measure is
defective, with total mass `1 - L`.

Here `emissionLaw` is defined directly by its density. That it is the law of the first emission
scale of the Poisson process with intensity `K`, and that the Sudakov factor is the probability of
no emission under that process, is proved in `EpsilonEridani.QFT.Shower.EmissionProcess`
(`EpsilonEridani.QFT.Shower.comap_map_lastOccurrence`,
`EpsilonEridani.QFT.Shower.measure_apply_Ioc_eq_zero_eq_sudakov`).

The hypotheses of the probabilistic statements are `K` non-negative on the scales below `T`, the
Sudakov factor differentiable below `T` with the Sudakov density as its derivative and continuous
from the left at `T`, and the integrated kernel diverging as the scale falls. The kernel above `T`
never enters, so a kernel cut off or stepped at the hard scale is covered. The two facts about the
Sudakov factor hold for a kernel continuous below `T` (`emissionLaw_Iic_of_continuousOn`) and, with
no continuity, for a non-negative kernel with a primitive `Γ` below `T`, where the Sudakov factor is
`exp (Γ t - Γ T)` (`emissionLaw_Iic_of_hasDerivAt`). The divergence is what makes
`emissionLaw K T` a probability measure (`isProbabilityMeasure_emissionLaw`); without it the
Sudakov factor stays above its positive limit, and `emissionCDF K T` has no quantile function at
all.
The increments of the distribution function need less: `emissionLaw_Ioc` assumes only that the
kernel is non-negative and locally integrable.

`hasLaw_emissionLaw_of_isQuantileFunction` is the sampling theorem, stated for an arbitrary
inverse of the distribution function through `EpsilonEridani.IsQuantileFunction`: an
implementation inverts the Sudakov factor in whatever closed form its kernel allows, which the
characterisation accepts without being told the formula. For a positive kernel with primitive `Γ`
the inverse is the sampler `Γ⁻¹(Γ T + log u)` (`isQuantileFunction_emissionCDF_of_hasDerivAt` and
`hasLaw_emissionLaw_of_hasDerivAt`, which take any right inverse of `Γ` below `Γ T` with values
below `T`). For a constant kernel of rate `r` this is `u ↦ T + log u / r`
(`hasLaw_add_log_div_emissionLaw_const`).

The veto algorithm samples this same law through an overestimating kernel whose inverse is
available. The identity that makes it unbiased is proved in `EpsilonEridani.QFT.Shower.Sudakov`,
and `EpsilonEridani.QFT.Shower.Veto` identifies the law of its kernel-composition model, for
continuous kernels, with `emissionLaw`. In `QFT/Shower/FirstAcceptance.lean`,
`EpsilonEridani.QFT.Shower.hasLaw_stoppedValue_vetoAcceptanceTime` gives the same law at
first acceptance for continuous rates `0 ≤ K ≤ G` with divergent integrated true intensity.
The identification with `emissionLaw` for merely measurable rates remains open.

## Main definitions

* `EpsilonEridani.QFT.Shower.emissionLaw`: the measure with the Sudakov density below the hard
  scale.
* `EpsilonEridani.QFT.Shower.emissionCDF`: its distribution function.

## Main results

* `EpsilonEridani.QFT.Shower.integral_Iic_mul_sudakov`: the Sudakov density integrates to the
  Sudakov factor, less its limit at `-∞`, on the scales below `x`.
* `EpsilonEridani.QFT.Shower.emissionLaw_Iic` and
  `EpsilonEridani.QFT.Shower.isProbabilityMeasure_emissionLaw`: the distribution function of
  `emissionLaw` is `emissionCDF`, and its total mass is one.
* `EpsilonEridani.QFT.Shower.emissionLaw_Iic_of_continuousOn` and
  `EpsilonEridani.QFT.Shower.emissionLaw_Iic_of_hasDerivAt`: the same distribution function, for
  a continuous kernel and for a non-negative kernel with a primitive.
* `EpsilonEridani.QFT.Shower.integral_mul_sudakov` and
  `EpsilonEridani.QFT.Shower.emissionLaw_Ioc`: the integral of the Sudakov density between two
  scales, and the mass of an interval of scales, for a locally integrable kernel.
* `EpsilonEridani.QFT.Shower.cdf_emissionLaw`: `emissionCDF` is the distribution function of the
  law, in the sense of `ProbabilityTheory.cdf`.
* `EpsilonEridani.QFT.Shower.hasLaw_emissionLaw_of_isQuantileFunction`,
  `EpsilonEridani.QFT.Shower.hasLaw_emissionLaw_of_hasDerivAt` and
  `EpsilonEridani.QFT.Shower.hasLaw_add_log_div_emissionLaw_const`: the scale sampler draws from
  `emissionLaw`, for any inverse of its distribution function, for the sampler `Γ⁻¹(Γ T + log u)`
  of a kernel with primitive `Γ`, and for a constant kernel.
* `EpsilonEridani.QFT.Shower.emissionLaw_const`: for a constant kernel, `emissionLaw` is the law
  of the hard scale less an exponential variate.

## References

* T. Sjöstrand, *A model for initial state parton showers*, Phys. Lett. B 157 (1985) 321, for the
  veto algorithm and the Sudakov density it samples.
* S. Plätzer and M. Sjödahl, *The Sudakov veto algorithm reloaded*, Eur. Phys. J. Plus 127 (2012)
  26.
-/

public section

open MeasureTheory Measure Set Filter Topology ProbabilityTheory

open scoped ENNReal

namespace EpsilonEridani

namespace QFT

namespace Shower

variable {K : ℝ → ℝ} {T x : ℝ}

/-- The *Sudakov emission law*: the measure with density `K t * sudakov K t T` -- the rate at `t`
times the Sudakov factor between `t` and `T` -- against Lebesgue measure on the scales below the
hard scale `T`. -/
noncomputable def emissionLaw (K : ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal (K t * sudakov K t T)

/-- `emissionLaw` unfolded: Lebesgue measure on the scales below the hard scale, with the Sudakov
density. This is the form to use with the `withDensity` API. -/
theorem emissionLaw_def (K : ℝ → ℝ) (T : ℝ) :
    emissionLaw K T =
      (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal (K t * sudakov K t T) :=
  (rfl)

/-- A density of the form of the Sudakov density, `k t * sudakov L t T` with a rate `k` almost
everywhere measurable on the scales below `T` and a kernel `L` integrable between each of those
scales and `T`, is almost everywhere measurable there, as the `withDensity` API requires. -/
theorem aemeasurable_ofReal_mul_sudakov {k L : ℝ → ℝ}
    (hk : AEMeasurable k (volume.restrict (Iic T)))
    (hL : ∀ t ≤ T, IntervalIntegrable L volume t T) :
    AEMeasurable (fun t => ENNReal.ofReal (k t * sudakov L t T)) (volume.restrict (Iic T)) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (hk.mul ((continuousOn_sudakov hL).aemeasurable measurableSet_Iic))

/-- `emissionLaw` gives no mass to a single scale, since it has a density against Lebesgue
measure. -/
instance (K : ℝ → ℝ) (T : ℝ) : NullSingletonClass (emissionLaw K T) := by
  rw [emissionLaw_def]
  infer_instance

/-- `emissionLaw` is σ-finite for every kernel, since it has a real-valued density against
Lebesgue measure. -/
instance (K : ℝ → ℝ) (T : ℝ) : SigmaFinite (emissionLaw K T) := by
  rw [emissionLaw_def]
  infer_instance

/-- The Sudakov factor below the hard scale `T`, and `1` above it. This is the distribution
function of `emissionLaw K T` when the kernel is non-negative and either continuous or with a
primitive below `T`, and its integral diverges as the scale falls (`emissionLaw_Iic`,
`cdf_emissionLaw`, `emissionLaw_Iic_of_continuousOn`, `emissionLaw_Iic_of_hasDerivAt`). If the
integrated kernel instead converges, so that the Sudakov factor tends to a limit `L` at `-∞`, the
law is defective, with total mass `1 - L` (`emissionLaw_Iic_of_tendsto`). The kernel above `T`
does not enter. -/
noncomputable def emissionCDF (K : ℝ → ℝ) (T : ℝ) (x : ℝ) : ℝ := sudakov K (min x T) T

/-- The value of `emissionCDF` at every scale: the Sudakov factor from the scale, capped at the
hard scale. -/
theorem emissionCDF_apply (K : ℝ → ℝ) (T x : ℝ) : emissionCDF K T x = sudakov K (min x T) T :=
  (rfl)

/-- Below the hard scale, `emissionCDF` is the Sudakov factor. -/
theorem emissionCDF_of_le (hx : x ≤ T) : emissionCDF K T x = sudakov K x T := by
  rw [emissionCDF_apply, min_eq_left hx]

/-- Above the hard scale, `emissionCDF` is `1`. -/
theorem emissionCDF_of_ge (hx : T ≤ x) : emissionCDF K T x = 1 := by
  rw [emissionCDF_apply, min_eq_right hx, sudakov_self]

/-- The Sudakov density is non-negative where the kernel is. -/
theorem mul_sudakov_nonneg {t : ℝ} (hKt : 0 ≤ K t) (T : ℝ) : 0 ≤ K t * sudakov K t T :=
  mul_nonneg hKt (sudakov_pos K t T).le

/-- `emissionCDF` is non-negative. -/
theorem emissionCDF_nonneg (K : ℝ → ℝ) (T x : ℝ) : 0 ≤ emissionCDF K T x :=
  (sudakov_pos K _ T).le

/-! ### The distribution function

The computation of `emissionLaw K T (Iic x)` needs of the kernel only that it be non-negative
below `T`, and that the Sudakov factor be differentiable below `T`, with the Sudakov density as its
derivative, and continuous from the left at `T`. Those two facts about the Sudakov factor hold for
a kernel continuous below `T` (`hasDerivAt_sudakov_of_continuousOn`,
`continuousOn_sudakov_of_continuousOn`) and for a non-negative kernel with a primitive below `T`
(`hasDerivAt_sudakov_of_hasDerivAt`, `continuousOn_sudakov_of_hasDerivAt`); the statements below
take them as hypotheses, and `emissionLaw_Iic_of_continuousOn` and `emissionLaw_Iic_of_hasDerivAt`
are the two cases. -/

/-- The Sudakov factor is continuous from the left at every scale below the hard scale. -/
private theorem continuousWithinAt_sudakov_Iic
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T) (hx : x ≤ T) :
    ContinuousWithinAt (fun s => sudakov K s T) (Iic x) x :=
  ((continuousOn_Iic_of_continuousWithinAt hc fun t ht => (hD t ht).continuousAt) x hx).mono
    (Iic_subset_Iic.2 hx)

/-- The Sudakov factor `sudakov K s T` increases with the lower scale `s` up to the hard scale, for
a non-negative kernel: its derivative there is the Sudakov density. -/
theorem monotoneOn_sudakov_Iic (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T) :
    MonotoneOn (fun s => sudakov K s T) (Iic T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => K t * sudakov K t T)
    (convex_Iic T) (continuousOn_Iic_of_continuousWithinAt hc fun t ht => (hD t ht).continuousAt)
    (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Iic] at ht
    exact (hD t ht).hasDerivWithinAt
  · rw [interior_Iic] at ht
    exact mul_sudakov_nonneg (hK0 t ht) T

/-- The Sudakov density is integrable on every left-infinite interval of scales below the hard
scale, when the Sudakov factor, with the Sudakov density as its derivative below `T`, has a limit
at `-∞`. -/
theorem integrableOn_Iic_mul_sudakov (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T) {L : ℝ}
    (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (hx : x ≤ T) :
    IntegrableOn (fun t => K t * sudakov K t T) (Iic x) :=
  integrableOn_Iic_deriv_of_nonneg (continuousWithinAt_sudakov_Iic hD hc hx)
    (fun t ht => hD t (lt_of_lt_of_le ht hx))
    (fun t ht => mul_sudakov_nonneg (hK0 t (lt_of_lt_of_le ht hx)) T) hL

/-- **The Sudakov density integrates to the Sudakov factor.** On the scales below `x ≤ T`, the
integral of the Sudakov density is `sudakov K x T` less the limit `L` of the Sudakov factor at
`-∞`, by the fundamental theorem of calculus on the left-infinite interval of scales. -/
theorem integral_Iic_mul_sudakov (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T) {L : ℝ}
    (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (hx : x ≤ T) :
    ∫ t in Iic x, K t * sudakov K t T = sudakov K x T - L :=
  integral_Iic_of_hasDerivAt_of_nonneg (continuousWithinAt_sudakov_Iic hD hc hx)
    (fun t ht => hD t (lt_of_lt_of_le ht hx))
    (fun t ht => mul_sudakov_nonneg (hK0 t (lt_of_lt_of_le ht hx)) T) hL

/-- The mass `emissionLaw` gives to a measurable set, as a `lintegral` of the Sudakov density over
the part of that set below the hard scale. -/
theorem emissionLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    emissionLaw K T s = ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (K t * sudakov K t T) := by
  rw [emissionLaw_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- `emissionLaw` gives no mass above the hard scale: it sees only the part of a set below `T`. -/
theorem emissionLaw_inter_Iic {s : Set ℝ} (hs : MeasurableSet s) :
    emissionLaw K T s = emissionLaw K T (s ∩ Iic T) := by
  rw [emissionLaw_apply hs, emissionLaw_apply (hs.inter measurableSet_Iic), inter_assoc,
    inter_self]

/-- Below the hard scale, `emissionLaw` gives a left-infinite interval the Sudakov factor at its
end, less the limit `L` of the Sudakov factor at `-∞`. -/
theorem emissionLaw_Iic_of_tendsto (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T) {L : ℝ}
    (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (hx : x ≤ T) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (sudakov K x T - L) := by
  rw [emissionLaw_apply measurableSet_Iic, Iic_inter_Iic, inf_eq_left.2 hx,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Iic_mul_sudakov hK0 hD hc hL hx)
      (by
        rw [← restrict_congr_set Iio_ae_eq_Iic]
        exact (ae_restrict_mem measurableSet_Iio).mono fun t ht =>
          mul_sudakov_nonneg (hK0 t (lt_of_lt_of_le ht hx)) T),
    integral_Iic_mul_sudakov hK0 hD hc hL hx]

/-- `emissionLaw` gives no mass above the hard scale. -/
theorem emissionLaw_Iic_of_ge (hx : T ≤ x) :
    emissionLaw K T (Iic x) = emissionLaw K T (Iic T) := by
  rw [emissionLaw_inter_Iic measurableSet_Iic, Iic_inter_Iic, inf_eq_right.2 hx]

/-- `emissionLaw` has total mass at most one, whether or not the integrated kernel diverges as the
scale falls: the Sudakov factor increases to `1` at the hard scale from a limit `L ≥ 0` at `-∞`,
and the total mass is `1 - L` (`emissionLaw_Iic_of_tendsto`). -/
theorem emissionLaw_univ_le_one (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T) :
    emissionLaw K T univ ≤ 1 := by
  have hg : Monotone fun s => sudakov K (min s T) T := fun s s' hss' =>
    monotoneOn_sudakov_Iic hK0 hD hc (min_le_right s T) (min_le_right s' T)
      (min_le_min_right T hss')
  have hL := tendsto_atBot_ciInf hg ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact (sudakov_pos K _ T).le⟩
  have hL0 : 0 ≤ ⨅ s, sudakov K (min s T) T := le_ciInf fun s => (sudakov_pos K _ T).le
  rw [emissionLaw_inter_Iic MeasurableSet.univ, univ_inter,
    emissionLaw_Iic_of_tendsto hK0 hD hc (hL.congr' ((eventually_le_atBot T).mono fun t ht => by
      simp only [min_eq_left ht])) le_rfl, sudakov_self, ENNReal.ofReal_le_one]
  linarith

/-- **The distribution function of `emissionLaw` is `emissionCDF`**, at every scale: below the
hard scale it is the Sudakov factor, and above it the mass is exhausted. -/
theorem emissionLaw_Iic (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (x : ℝ) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (emissionCDF K T x) := by
  have hL := tendsto_sudakov_atBot hdiv
  rcases le_or_gt x T with hx | hx
  · rw [emissionLaw_Iic_of_tendsto hK0 hD hc hL hx, sub_zero, emissionCDF_of_le hx]
  · rw [emissionLaw_Iic_of_ge hx.le, emissionLaw_Iic_of_tendsto hK0 hD hc hL le_rfl, sub_zero,
      sudakov_self, emissionCDF_of_ge hx.le]

/-- The distribution function of `emissionLaw` is `emissionCDF`, for a kernel continuous and
non-negative below the hard scale whose integral diverges as the scale falls. -/
theorem emissionLaw_Iic_of_continuousOn (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (x : ℝ) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (emissionCDF K T x) :=
  emissionLaw_Iic hK0 (fun _ ht => hasDerivAt_sudakov_of_continuousOn hK ht)
    (continuousOn_sudakov_of_continuousOn hK T self_mem_Iic) hdiv x

/-! ### The mass of an interval of scales

For the increments of the distribution function, rather than its values, the local integrability of
the kernel is enough: the Sudakov factor is then absolutely continuous in its lower scale, with the
Sudakov density as its derivative almost everywhere. -/

/-- **The Sudakov density integrates to the increment of the Sudakov factor**, for a kernel
integrable between `x` and `T`. Neither the sign nor the continuity of the kernel is assumed. -/
theorem integral_mul_sudakov (hK : IntervalIntegrable K volume x T) :
    ∫ t in x..T, K t * sudakov K t T = 1 - sudakov K x T := by
  have hexp : (fun t => sudakov K t T) = Real.exp ∘ fun t => ∫ s in T..t, K s := by
    funext t
    rw [sudakov, intervalIntegral.integral_symm, neg_neg, Function.comp_apply]
  have hac : AbsolutelyContinuousOnInterval (fun t => sudakov K t T) x T := hexp ▸
    (hK.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).comp_of_contDiffAt
      fun _ _ => Real.contDiff_exp.contDiffAt
  rw [← sudakov_self K T, ← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae (hK.ae_hasDerivAt_integral.mono fun t ht hmem => ?_)
  have hd := (ht (uIoc_subset_uIcc hmem) T right_mem_uIcc).exp
  rw [hexp, Function.comp_def, hd.deriv, mul_comm]
  exact congrArg (· * K t) (congrFun hexp t)

/-- The mass `emissionLaw` gives to an interval of scales is the increment of `emissionCDF` across
it, for a kernel non-negative below the hard scale and integrable between every scale below it and
the hard scale. The integrated kernel need not diverge as the scale falls. -/
theorem emissionLaw_Ioc (hK0 : ∀ t < T, 0 ≤ K t)
    (hK : ∀ t ≤ T, IntervalIntegrable K volume t T) {a b : ℝ} (hab : a ≤ b) :
    emissionLaw K T (Ioc a b) = ENNReal.ofReal (emissionCDF K T b - emissionCDF K T a) := by
  have haT := min_le_right a T
  have hbT := min_le_right b T
  have hle : min a T ≤ min b T := min_le_min_right T hab
  have hint : ∀ {t}, t ≤ T → IntervalIntegrable (fun t => K t * sudakov K t T) volume t T :=
    fun ht => (hK _ ht).mul_continuousOn
      ((continuousOn_sudakov hK).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Iic_self))
  have hint' := (hint haT).trans (hint hbT).symm
  have hset : Ioc a b ∩ Iic T = Ioc (min a T) (min b T) := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Iic, min_lt_iff, le_min_iff]
    exact ⟨fun h => ⟨.inl h.1.1, h.1.2, h.2⟩,
      fun h => ⟨⟨h.1.resolve_right h.2.2.not_gt, h.2.1⟩, h.2.2⟩⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (min a T) (min b T))] fun t => K t * sudakov K t T := by
    rw [← restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      mul_sudakov_nonneg (hK0 t (ht.2.trans_le hbT)) T
  rw [emissionLaw_apply measurableSet_Ioc, hset, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint') hnn,
    ← intervalIntegral.integral_of_le hle, emissionCDF_apply, emissionCDF_apply]
  congr 1
  linarith [intervalIntegral.integral_add_adjacent_intervals hint' (hint hbT),
    integral_mul_sudakov (hK _ haT), integral_mul_sudakov (hK _ hbT)]

/-- `emissionLaw` is a probability measure when the integrated kernel diverges as the scale
falls. -/
theorem isProbabilityMeasure_emissionLaw (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsProbabilityMeasure (emissionLaw K T) := by
  refine ⟨?_⟩
  rw [emissionLaw_inter_Iic MeasurableSet.univ, univ_inter, emissionLaw_Iic hK0 hD hc hdiv T,
    emissionCDF_of_ge le_rfl, ENNReal.ofReal_one]

/-- `emissionLaw` is a probability measure for a kernel continuous and non-negative below the hard
scale whose integral diverges as the scale falls. -/
theorem isProbabilityMeasure_emissionLaw_of_continuousOn (hK : ContinuousOn K (Iic T))
    (hK0 : ∀ t < T, 0 ≤ K t) (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsProbabilityMeasure (emissionLaw K T) :=
  isProbabilityMeasure_emissionLaw hK0 (fun _ ht => hasDerivAt_sudakov_of_continuousOn hK ht)
    (continuousOn_sudakov_of_continuousOn hK T self_mem_Iic) hdiv

/-- The distribution function of `emissionLaw` is `emissionCDF`, in the sense of
`ProbabilityTheory.cdf`. -/
theorem cdf_emissionLaw (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    cdf (emissionLaw K T) = emissionCDF K T := by
  have := isProbabilityMeasure_emissionLaw hK0 hD hc hdiv
  funext x
  rw [cdf_eq_real, measureReal_def, emissionLaw_Iic hK0 hD hc hdiv x,
    ENNReal.toReal_ofReal (emissionCDF_nonneg K T x)]

/-- The distribution function of `emissionLaw` is `emissionCDF`, for a kernel continuous and
non-negative below the hard scale whose integral diverges as the scale falls. -/
theorem cdf_emissionLaw_of_continuousOn (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    cdf (emissionLaw K T) = emissionCDF K T :=
  cdf_emissionLaw hK0 (fun _ ht => hasDerivAt_sudakov_of_continuousOn hK ht)
    (continuousOn_sudakov_of_continuousOn hK T self_mem_Iic) hdiv

/-- **The scale sampler draws from the Sudakov emission law.** Any inverse of the Sudakov
distribution function, applied to one uniform variate on `[0, 1]`, has law `emissionLaw K T`.

This is the specification of the scale-sampling step of a parton shower: the characterisation
`IsQuantileFunction` asks only that `q u` be the least scale whose Sudakov factor reaches `u`, so
an implementation may invert its own kernel in whatever closed form it has. -/
theorem hasLaw_emissionLaw_of_isQuantileFunction (hK0 : ∀ t < T, 0 ≤ K t)
    (hD : ∀ t < T, HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t)
    (hc : ContinuousWithinAt (fun s => sudakov K s T) (Iic T) T)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop)
    {q : ℝ → ℝ} (h : IsQuantileFunction (emissionCDF K T) q) :
    HasLaw q (emissionLaw K T) (volume.restrict (Icc (0 : ℝ) 1)) :=
  have := isProbabilityMeasure_emissionLaw hK0 hD hc hdiv
  h.hasLaw (emissionLaw_Iic hK0 hD hc hdiv)

/-! ### A kernel with an invertible primitive

The scale sampler `Γ⁻¹(Γ T + log u)`: for a positive kernel `K` with primitive `Γ` below the hard
scale, the Sudakov factor is `exp (Γ x - Γ T)`
(`EpsilonEridani.QFT.Shower.eqOn_sudakov_of_hasDerivAt`), so the
characterisation of a quantile function of `emissionCDF` reduces to the monotonicity of `Γ`. Only
a right inverse `g` of `Γ` below `Γ T`, with values below `T`, is needed, since
`Γ T + log u < Γ T` for every variate `u` in the open unit interval. -/

variable {Γ g : ℝ → ℝ}

/-- A positive kernel's primitive `Γ`, continuous on the scales up to the hard scale, is strictly
increasing there. -/
private theorem strictMonoOn_Iic_of_hasDerivAt (hK0 : ∀ t < T, 0 < K t)
    (hc : ContinuousOn Γ (Iic T)) (hΓ : ∀ t < T, HasDerivAt Γ (K t) t) : StrictMonoOn Γ (Iic T) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic T) hc
    (fun t ht => (hΓ t (by rwa [interior_Iic] at ht)).hasDerivWithinAt)
    (fun t ht => hK0 t (by rwa [interior_Iic] at ht))

/-- **The distribution function of `emissionLaw` for a kernel with a primitive.** For a kernel
`K` non-negative with primitive `Γ` below the hard scale, `Γ` continuous from the left at `T`, and
the integrated kernel diverging as the scale falls, the distribution function of `emissionLaw K T`
is `emissionCDF K T`. No continuity of `K` is assumed: below `T` the Sudakov factor is
`exp (Γ t - Γ T)`, whose derivative is the Sudakov density. -/
theorem emissionLaw_Iic_of_hasDerivAt (hK0 : ∀ t < T, 0 ≤ K t)
    (hΓc : ContinuousWithinAt Γ (Iic T) T) (hΓ : ∀ t < T, HasDerivAt Γ (K t) t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (x : ℝ) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (emissionCDF K T x) :=
  emissionLaw_Iic hK0 (fun _ ht => hasDerivAt_sudakov_of_hasDerivAt hK0 hΓc hΓ ht)
    (continuousOn_sudakov_of_hasDerivAt hK0 hΓc hΓ T self_mem_Iic) hdiv x

/-- **The scale sampler `Γ⁻¹(Γ T + log u)` inverts the Sudakov distribution function.** For a
kernel `K` positive with primitive `Γ` below the hard scale, `Γ` continuous from the left at `T`,
and `g` a right inverse of `Γ` below `Γ T` with values below `T`, `u ↦ g (Γ T + log u)` is a
quantile function of `emissionCDF K T`. -/
theorem isQuantileFunction_emissionCDF_of_hasDerivAt (hK0 : ∀ t < T, 0 < K t)
    (hΓc : ContinuousWithinAt Γ (Iic T) T) (hΓ : ∀ t < T, HasDerivAt Γ (K t) t)
    (hgT : ∀ y < Γ T, g y ≤ T) (hg : ∀ y < Γ T, Γ (g y) = y) :
    IsQuantileFunction (emissionCDF K T) (fun u => g (Γ T + Real.log u)) := by
  have hc := continuousOn_Iic_of_continuousWithinAt hΓc fun t ht => (hΓ t ht).continuousAt
  have hmono := strictMonoOn_Iic_of_hasDerivAt hK0 hc hΓ
  refine isQuantileFunction_iff.2 fun u hu x => ?_
  have hy : Γ T + Real.log u < Γ T := by linarith [Real.log_neg hu.1 hu.2]
  rcases le_or_gt T x with hx | hx
  · rw [emissionCDF_of_ge hx]
    exact iff_of_true ((hgT _ hy).trans hx) hu.2.le
  · rw [← hmono.le_iff_le (hgT _ hy) hx.le, hg _ hy, emissionCDF_of_le hx.le,
      show sudakov K x T = Real.exp (Γ x - Γ T) from
        eqOn_sudakov_of_hasDerivAt (fun s hs => (hK0 s hs).le) hΓc hΓ (mem_Iic.2 hx.le),
      ← Real.log_le_iff_le_exp hu.1]
    constructor <;> intro h <;> linarith

/-- **The scale sampler for a kernel with an invertible primitive.** For a kernel `K` positive
with primitive `Γ` below the hard scale, `Γ` continuous from the left at `T`, and `g` a right
inverse of `Γ` below `Γ T` with values below `T`, the sampler `u ↦ g (Γ T + log u)` on `[0, 1]`
with Lebesgue measure has law `emissionLaw K T`. Neither the continuity of `K` nor the divergence
of the integrated kernel is assumed: the derivative and continuity of the Sudakov factor come from
`Γ` (`hasDerivAt_sudakov_of_hasDerivAt`, `continuousOn_sudakov_of_hasDerivAt`), and `Γ` takes every
value below `Γ T`, so it tends to `-∞` and the integrated kernel diverges with it
(`EpsilonEridani.tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto`). -/
theorem hasLaw_emissionLaw_of_hasDerivAt (hK0 : ∀ t < T, 0 < K t)
    (hΓc : ContinuousWithinAt Γ (Iic T) T) (hΓ : ∀ t < T, HasDerivAt Γ (K t) t)
    (hgT : ∀ y < Γ T, g y ≤ T) (hg : ∀ y < Γ T, Γ (g y) = y) :
    HasLaw (fun u => g (Γ T + Real.log u)) (emissionLaw K T) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmono := strictMonoOn_Iic_of_hasDerivAt hK0
    (continuousOn_Iic_of_continuousWithinAt hΓc fun t ht => (hΓ t ht).continuousAt) hΓ
  have hbot : Tendsto Γ atBot atBot := tendsto_atBot_atBot.2 fun M => by
    have hy : min M (Γ T - 1) < Γ T := (min_le_right _ _).trans_lt (sub_one_lt _)
    have hgy : g (min M (Γ T - 1)) ∈ Iic T := hgT _ hy
    refine ⟨g (min M (Γ T - 1)), fun s hs => ?_⟩
    calc Γ s ≤ Γ (g (min M (Γ T - 1))) := hmono.monotoneOn (mem_Iic.2 (hs.trans hgy)) hgy hs
      _ = min M (Γ T - 1) := hg _ hy
      _ ≤ M := min_le_left _ _
  have hK0' : ∀ t < T, 0 ≤ K t := fun t ht => (hK0 t ht).le
  exact hasLaw_emissionLaw_of_isQuantileFunction hK0'
    (fun _ ht => hasDerivAt_sudakov_of_hasDerivAt hK0' hΓc hΓ ht)
    (continuousOn_sudakov_of_hasDerivAt hK0' hΓc hΓ T self_mem_Iic)
    (tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto hΓc hΓ hK0' hbot)
    (isQuantileFunction_emissionCDF_of_hasDerivAt hK0 hΓc hΓ hgT hg)

/-! ### The constant kernel

The instance where every ingredient is in closed form: a constant emission rate `r`, with
primitive `Γ t = r * t`. The Sudakov factor is `exp (-(T - t) r)`
(`EpsilonEridani.QFT.Shower.sudakov_const`), so the sampler is `u ↦ T + log u / r` and, for
`0 < r`, `emissionLaw` is the law of the hard scale less an exponential variate of rate `r`
(`emissionLaw_const`). -/

variable {r : ℝ}

/-- The sampler `Γ⁻¹(Γ T + log u)` for the constant kernel, `Γ t = r * t`, is `T + log u / r`. -/
private theorem add_log_div_eq (hr : 0 < r) (T : ℝ) :
    (fun u => T + Real.log u / r) = fun u => (r * T + Real.log u) / r :=
  funext fun u => by rw [add_div, mul_div_cancel_left₀ T hr.ne']

/-- `u ↦ T + log u / r` inverts the Sudakov distribution function of a constant kernel of rate
`r`: the case `Γ t = r * t` of `isQuantileFunction_emissionCDF_of_hasDerivAt`. -/
theorem isQuantileFunction_emissionCDF_const (hr : 0 < r) (T : ℝ) :
    IsQuantileFunction (emissionCDF (fun _ => r) T) (fun u => T + Real.log u / r) := by
  rw [add_log_div_eq hr T]
  exact isQuantileFunction_emissionCDF_of_hasDerivAt (Γ := fun t => r * t) (g := fun y => y / r)
    (fun _ _ => hr) (continuous_const.mul continuous_id).continuousWithinAt
    (fun _ _ => hasDerivAt_const_mul r)
    (fun _ hy => (div_le_iff₀' hr).2 hy.le) fun y _ => mul_div_cancel₀ y hr.ne'

/-- **The scale sampler for a constant kernel.** On `[0, 1]` with Lebesgue measure,
`u ↦ T + log u / r` has law `emissionLaw` of the constant kernel of rate `r`. -/
theorem hasLaw_add_log_div_emissionLaw_const (hr : 0 < r) (T : ℝ) :
    HasLaw (fun u => T + Real.log u / r) (emissionLaw (fun _ => r) T)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [add_log_div_eq hr T]
  exact hasLaw_emissionLaw_of_hasDerivAt (Γ := fun t => r * t) (g := fun y => y / r)
    (fun _ _ => hr) (continuous_const.mul continuous_id).continuousWithinAt
    (fun _ _ => hasDerivAt_const_mul r)
    (fun _ hy => (div_le_iff₀' hr).2 hy.le) fun y _ => mul_div_cancel₀ y hr.ne'

/-- **The emission law of a constant kernel is a shifted exponential law.** For a constant
kernel of rate `r > 0`, `emissionLaw` is the law of the hard scale `T` less an exponential
variate of rate `r`. -/
theorem emissionLaw_const (hr : 0 < r) (T : ℝ) :
    emissionLaw (fun _ => r) T = (expMeasure r).map fun s => T - s := by
  have h := (hasLaw_map (P := expMeasure r) (X := fun s => T - s)
    (by fun_prop)).comp (hasLaw_neg_log_div_expMeasure hr)
  rw [← (hasLaw_add_log_div_emissionLaw_const hr T).map_eq, ← h.map_eq]
  congr 1
  funext u
  simp only [Function.comp_apply]
  ring

end Shower

end QFT

end EpsilonEridani
