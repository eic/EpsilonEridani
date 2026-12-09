/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import EpsilonEridani.Mathematics.Probability.InverseTransform
public import EpsilonEridani.QFT.Shower.Sudakov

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
gives `sudakov K x T - L` for the limit `L` (`emissionLaw_Iic_of_le`), and the measure is
defective, with total mass `1 - L`.

That `emissionLaw K T` is the law of the first emission scale of a shower, i.e. that the Sudakov
factor is the probability of no emission under an emission process with intensity `K`, is not
proved here: no emission process is built in this file, and `emissionLaw` is defined directly by
its density.

The hypotheses of the probabilistic statements are `K` continuous and non-negative on the scales
below `T`, and the integrated kernel diverging as the scale falls. The kernel above `T` never
enters, so a kernel cut off or stepped at the hard scale is covered. The divergence is what makes
`emissionLaw K T` a probability measure (`isProbabilityMeasure_emissionLaw`); without it the
Sudakov factor stays above its positive limit, and `emissionCDF K T` has no quantile function at
all.

`hasLaw_emissionLaw_of_isQuantileFunction` is the sampling theorem, stated for an arbitrary
inverse of the distribution function through `EpsilonEridani.IsQuantileFunction`: an
implementation inverts the Sudakov factor in whatever closed form its kernel allows, which the
characterisation accepts without being told the formula. For a positive kernel with primitive `Γ`
the inverse is the sampler `Γ⁻¹(Γ T + log u)` (`isQuantileFunction_emissionCDF_of_hasDerivAt` and
`hasLaw_emissionLaw_of_hasDerivAt`, which take any right inverse of `Γ` below `Γ T` with values
below `T`). For a constant kernel of rate `r` this is `u ↦ T + log u / r`
(`hasLaw_add_log_div_emissionLaw_const`).

The veto algorithm, which samples this same law through an overestimating kernel whose inverse is
available, is the subject of `EpsilonEridani.QFT.Shower.Sudakov`; the identity that makes it
unbiased is proved there, and the law of its output is not treated here.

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

/-- The Sudakov factor below the hard scale `T`, and `1` above it. This is the distribution
function of `emissionLaw K T` when the kernel is continuous and non-negative below `T` and its
integral diverges as the scale falls (`emissionLaw_Iic`, `cdf_emissionLaw`). If the integrated
kernel instead converges, so that the Sudakov factor tends to a limit `L` at `-∞`, the law is
defective, with total mass `1 - L` (`emissionLaw_Iic_of_le`). The kernel above `T` does not
enter. -/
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

/-- The Sudakov density is continuous on the scales below the hard scale, for a kernel continuous
there. -/
theorem continuousOn_mul_sudakov (hK : ContinuousOn K (Iic T)) :
    ContinuousOn (fun t => K t * sudakov K t T) (Iic T) :=
  hK.mul (continuousOn_sudakov_of_continuousOn hK)

/-- The Sudakov density is integrable on every left-infinite interval of scales below the hard
scale, for a kernel continuous and non-negative there. -/
theorem integrableOn_Iic_mul_sudakov (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 ≤ K t)
    (hx : x ≤ T) : IntegrableOn (fun t => K t * sudakov K t T) (Iic x) := by
  have hcont : ContinuousOn (fun t => K t * sudakov K t T) (Iic x) :=
    (continuousOn_mul_sudakov hK).mono (Iic_subset_Iic.2 hx)
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (sudakov K x T) x
    (a := id) (l := atBot)
    (fun _ => ((hcont.mono Icc_subset_Iic_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    tendsto_id ((eventually_le_atBot x).mono fun y hy => ?_)
  simp only [id_eq]
  have hnorm : ∫ s in y..x, ‖K s * sudakov K s T‖ = ∫ s in y..x, K s * sudakov K s T :=
    intervalIntegral.integral_congr fun s hs => Real.norm_of_nonneg
      (mul_sudakov_nonneg (hK0 s (((uIcc_of_le hy) ▸ hs).2.trans hx)) T)
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
    ((continuousOn_sudakov_of_continuousOn hK).mono
      (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 hx)))
    (fun s hs => hasDerivAt_sudakov_of_continuousOn hK (hs.2.trans_le hx))
    ((hcont.mono Icc_subset_Iic_self).intervalIntegrable_of_Icc hy)]
  linarith [sudakov_pos K y T]

/-- **The Sudakov density integrates to the Sudakov factor.** On the scales below `x ≤ T`, the
integral of the Sudakov density is `sudakov K x T` less the limit `L` of the Sudakov factor at
`-∞`, by the fundamental theorem of calculus on the left-infinite interval of scales. -/
theorem integral_Iic_mul_sudakov (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 ≤ K t)
    {L : ℝ} (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (hx : x ≤ T) :
    ∫ t in Iic x, K t * sudakov K t T = sudakov K x T - L :=
  integral_Iic_of_hasDerivAt_of_tendsto
    ((continuousOn_sudakov_of_continuousOn hK x hx).mono (Iic_subset_Iic.2 hx))
    (fun _ ht => hasDerivAt_sudakov_of_continuousOn hK (lt_of_lt_of_le ht hx))
    (integrableOn_Iic_mul_sudakov hK hK0 hx) hL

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
theorem emissionLaw_Iic_of_le (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 ≤ K t) {L : ℝ}
    (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (hx : x ≤ T) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (sudakov K x T - L) := by
  rw [emissionLaw_apply measurableSet_Iic, Iic_inter_Iic, inf_eq_left.2 hx,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Iic_mul_sudakov hK hK0 hx)
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht =>
        mul_sudakov_nonneg (hK0 t ((mem_Iic.1 ht).trans hx)) T),
    integral_Iic_mul_sudakov hK hK0 hL hx]

/-- `emissionLaw` gives no mass above the hard scale. -/
theorem emissionLaw_Iic_of_ge (hx : T ≤ x) :
    emissionLaw K T (Iic x) = emissionLaw K T (Iic T) := by
  rw [emissionLaw_inter_Iic measurableSet_Iic, Iic_inter_Iic, inf_eq_right.2 hx]

/-- **The distribution function of `emissionLaw` is `emissionCDF`**, at every scale: below the
hard scale it is the Sudakov factor, and above it the mass is exhausted. -/
theorem emissionLaw_Iic (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (x : ℝ) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (emissionCDF K T x) := by
  have hL := tendsto_sudakov_atBot hdiv
  rcases le_or_gt x T with hx | hx
  · rw [emissionLaw_Iic_of_le hK hK0 hL hx, sub_zero, emissionCDF_of_le hx]
  · rw [emissionLaw_Iic_of_ge hx.le, emissionLaw_Iic_of_le hK hK0 hL le_rfl, sub_zero,
      sudakov_self, emissionCDF_of_ge hx.le]

/-- `emissionLaw` is a probability measure when the integrated kernel diverges as the scale
falls. -/
theorem isProbabilityMeasure_emissionLaw (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsProbabilityMeasure (emissionLaw K T) := by
  refine ⟨?_⟩
  rw [emissionLaw_inter_Iic MeasurableSet.univ, univ_inter,
    emissionLaw_Iic_of_le hK hK0 (tendsto_sudakov_atBot hdiv) le_rfl, sudakov_self,
    sub_zero, ENNReal.ofReal_one]

/-- The distribution function of `emissionLaw` is `emissionCDF`, in the sense of
`ProbabilityTheory.cdf`. -/
theorem cdf_emissionLaw (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    cdf (emissionLaw K T) = emissionCDF K T := by
  have := isProbabilityMeasure_emissionLaw hK hK0 hdiv
  funext x
  rw [cdf_eq_real, measureReal_def, emissionLaw_Iic hK hK0 hdiv x,
    ENNReal.toReal_ofReal (emissionCDF_nonneg K T x)]

/-- **The scale sampler draws from the Sudakov emission law.** Any inverse of the Sudakov
distribution function, applied to one uniform variate on `[0, 1]`, has law `emissionLaw K T`.

This is the specification of the scale-sampling step of a parton shower: the characterisation
`IsQuantileFunction` asks only that `q u` be the least scale whose Sudakov factor reaches `u`, so
an implementation may invert its own kernel in whatever closed form it has. -/
theorem hasLaw_emissionLaw_of_isQuantileFunction (hK : ContinuousOn K (Iic T))
    (hK0 : ∀ t ≤ T, 0 ≤ K t) (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop)
    {q : ℝ → ℝ} (h : IsQuantileFunction (emissionCDF K T) q) :
    HasLaw q (emissionLaw K T) (volume.restrict (Icc (0 : ℝ) 1)) :=
  have := isProbabilityMeasure_emissionLaw hK hK0 hdiv
  h.hasLaw (emissionLaw_Iic hK hK0 hdiv)

/-! ### A kernel with an invertible primitive

The scale sampler `Γ⁻¹(Γ T + log u)`: for a positive kernel `K` with primitive `Γ` below the hard
scale, the integrated kernel `∫_x^T K` is `Γ T - Γ x` (`sudakov_eq_of_hasDerivAt`), so the
characterisation of a quantile function of `emissionCDF` reduces to the monotonicity of `Γ`. Only
a right inverse `g` of `Γ` below `Γ T`, with values below `T`, is needed, since
`Γ T + log u < Γ T` for every variate `u` in the open unit interval. -/

variable {Γ g : ℝ → ℝ}

/-- A primitive of a kernel non-negative below the hard scale is monotone below the hard
scale. -/
theorem monotoneOn_Iic_of_hasDerivAt_nonneg (hΓ : ∀ t ≤ T, HasDerivAt Γ (K t) t)
    (hK0 : ∀ t ≤ T, 0 ≤ K t) : MonotoneOn Γ (Iic T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic T)
    (fun t ht => (hΓ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hΓ t (interior_subset (s := Iic T) ht)).hasDerivWithinAt)
    (fun t ht => hK0 t (interior_subset (s := Iic T) ht))

/-- A primitive of a kernel positive below the hard scale is strictly monotone below the hard
scale. -/
theorem strictMonoOn_Iic_of_hasDerivAt_pos (hΓ : ∀ t ≤ T, HasDerivAt Γ (K t) t)
    (hK0 : ∀ t ≤ T, 0 < K t) : StrictMonoOn Γ (Iic T) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic T)
    (fun t ht => (hΓ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hΓ t (interior_subset (s := Iic T) ht)).hasDerivWithinAt)
    (fun t ht => hK0 t (interior_subset (s := Iic T) ht))

/-- A kernel non-negative below the hard scale, with a primitive there, is integrable between
every scale below the hard scale and the hard scale. -/
theorem intervalIntegrable_of_hasDerivAt_nonneg (hΓ : ∀ t ≤ T, HasDerivAt Γ (K t) t)
    (hK0 : ∀ t ≤ T, 0 ≤ K t) {t : ℝ} (ht : t ≤ T) : IntervalIntegrable K volume t T :=
  intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (fun s hs => (hΓ s ((uIcc_of_le ht ▸ hs).2)).continuousAt.continuousWithinAt)
    (fun s hs => hΓ s (by rw [max_eq_right ht] at hs; exact hs.2.le))
    (fun s hs => hK0 s (by rw [max_eq_right ht] at hs; exact hs.2.le))

/-- **The integrated kernel diverges for a primitive taking every value below `Γ T`.** For a
non-negative kernel `K` with primitive `Γ` below the hard scale, and `g` a right inverse of `Γ`
below `Γ T` with values below `T`, the integrated kernel `∫_t^T K` tends to `+∞` as `t` falls. -/
theorem tendsto_integral_atBot_atTop_of_hasDerivAt (hK0 : ∀ t ≤ T, 0 ≤ K t)
    (hΓ : ∀ t ≤ T, HasDerivAt Γ (K t) t) (hgT : ∀ y < Γ T, g y ≤ T)
    (hg : ∀ y < Γ T, Γ (g y) = y) :
    Tendsto (fun t => ∫ s in t..T, K s) atBot atTop := by
  have hmono := monotoneOn_Iic_of_hasDerivAt_nonneg hΓ hK0
  have hbot : Tendsto Γ atBot atBot := tendsto_atBot_atBot.2 fun M => by
    have hy : min M (Γ T - 1) < Γ T := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨g (min M (Γ T - 1)), fun s hs => ?_⟩
    calc Γ s ≤ Γ (g (min M (Γ T - 1))) := hmono (hs.trans (hgT _ hy)) (hgT _ hy) hs
      _ = min M (Γ T - 1) := hg _ hy
      _ ≤ M := min_le_left _ _
  refine (tendsto_atTop_add_const_left atBot (Γ T) (tendsto_neg_atBot_atTop.comp hbot)).congr'
    ((eventually_le_atBot T).mono fun t ht => ?_)
  dsimp only [Function.comp_apply]
  rw [← sub_eq_add_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hΓ s ((uIcc_of_le ht ▸ hs).2)) (intervalIntegrable_of_hasDerivAt_nonneg hΓ hK0 ht)]

/-- **The scale sampler `Γ⁻¹(Γ T + log u)` inverts the Sudakov distribution function.** For a
kernel `K` positive with primitive `Γ` below the hard scale, and `g` a right inverse of `Γ` below
`Γ T` with values below `T`, `u ↦ g (Γ T + log u)` is a quantile function of `emissionCDF K T`. -/
theorem isQuantileFunction_emissionCDF_of_hasDerivAt (hK0 : ∀ t ≤ T, 0 < K t)
    (hΓ : ∀ t ≤ T, HasDerivAt Γ (K t) t) (hgT : ∀ y < Γ T, g y ≤ T)
    (hg : ∀ y < Γ T, Γ (g y) = y) :
    IsQuantileFunction (emissionCDF K T) (fun u => g (Γ T + Real.log u)) := by
  have hmono := strictMonoOn_Iic_of_hasDerivAt_pos hΓ hK0
  refine isQuantileFunction_iff.2 fun u hu x => ?_
  have hy : Γ T + Real.log u < Γ T := by linarith [Real.log_neg hu.1 hu.2]
  rcases le_or_gt T x with hx | hx
  · rw [emissionCDF_of_ge hx]
    exact iff_of_true ((hgT _ hy).trans hx) hu.2.le
  · rw [← hmono.le_iff_le (hgT _ hy) hx.le, hg _ hy, emissionCDF_of_le hx.le,
      sudakov_eq_of_hasDerivAt (fun s hs => hΓ s ((uIcc_of_le hx.le ▸ hs).2))
        (intervalIntegrable_of_hasDerivAt_nonneg hΓ (fun t ht => (hK0 t ht).le) hx.le),
      ← Real.log_le_iff_le_exp hu.1]
    constructor <;> intro h <;> linarith

/-- **The scale sampler for a kernel with an invertible primitive.** For a kernel `K` continuous
and positive with primitive `Γ` below the hard scale, and `g` a right inverse of `Γ` below `Γ T`
with values below `T`, the sampler `u ↦ g (Γ T + log u)` on `[0, 1]` with Lebesgue measure has
law `emissionLaw K T`. The divergence of the integrated kernel is not assumed: it follows from
`Γ` taking every value below `Γ T` (`tendsto_integral_atBot_atTop_of_hasDerivAt`). -/
theorem hasLaw_emissionLaw_of_hasDerivAt (hK : ContinuousOn K (Iic T)) (hK0 : ∀ t ≤ T, 0 < K t)
    (hΓ : ∀ t ≤ T, HasDerivAt Γ (K t) t) (hgT : ∀ y < Γ T, g y ≤ T)
    (hg : ∀ y < Γ T, Γ (g y) = y) :
    HasLaw (fun u => g (Γ T + Real.log u)) (emissionLaw K T) (volume.restrict (Icc (0 : ℝ) 1)) :=
  hasLaw_emissionLaw_of_isQuantileFunction hK (fun t ht => (hK0 t ht).le)
    (tendsto_integral_atBot_atTop_of_hasDerivAt (fun t ht => (hK0 t ht).le) hΓ hgT hg)
    (isQuantileFunction_emissionCDF_of_hasDerivAt hK0 hΓ hgT hg)

/-! ### The constant kernel

The instance where every ingredient is in closed form: a constant emission rate `r`, with
primitive `Γ t = r * t`. The Sudakov factor is `exp (-(T - t) r)`
(`EpsilonEridani.QFT.Shower.sudakov_const`), so the sampler is `u ↦ T + log u / r` and, for
`0 < r`, `emissionLaw` is the law of the hard scale less an exponential variate of rate `r`
(`emissionLaw_const`). -/

variable {r : ℝ}

/-- Below the hard scale, `emissionCDF` of a constant kernel of rate `r` is
`exp (-((T - x) * r))`. -/
theorem emissionCDF_const_of_le (hx : x ≤ T) :
    emissionCDF (fun _ => r) T x = Real.exp (-((T - x) * r)) := by
  rw [emissionCDF_of_le hx, sudakov_const]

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
    (fun _ _ => hr) (fun _ _ => hasDerivAt_const_mul r)
    (fun _ hy => (div_le_iff₀' hr).2 hy.le) fun y _ => mul_div_cancel₀ y hr.ne'

/-- **The scale sampler for a constant kernel.** On `[0, 1]` with Lebesgue measure,
`u ↦ T + log u / r` has law `emissionLaw` of the constant kernel of rate `r`. -/
theorem hasLaw_add_log_div_emissionLaw_const (hr : 0 < r) (T : ℝ) :
    HasLaw (fun u => T + Real.log u / r) (emissionLaw (fun _ => r) T)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [add_log_div_eq hr T]
  exact hasLaw_emissionLaw_of_hasDerivAt (Γ := fun t => r * t) (g := fun y => y / r)
    continuousOn_const (fun _ _ => hr) (fun _ _ => hasDerivAt_const_mul r)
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
