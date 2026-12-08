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
`emissionCdf K T`, the Sudakov factor capped at `1`, so that

`emissionLaw K T (Iic x) = ENNReal.ofReal (sudakov K x T)` for `x ≤ T`.

This is an improper fundamental theorem of calculus: the density is the derivative in the lower
limit of the Sudakov factor, whose limit at `-∞` is `0`. Without that limit the same computation
gives `sudakov K x T - L` for the limit `L` (`emissionLaw_Iic_of_le`), and the measure is
defective, with total mass `1 - L`.

That `emissionLaw K T` is the law of the first emission scale of a shower, i.e. that the Sudakov
factor is the probability of no emission under an emission process with intensity `K`, is not
proved here: no emission process is built in this file, and `emissionLaw` is defined directly by
its density.

The hypotheses of the probabilistic statements are `K` continuous and non-negative, and the
integrated kernel diverging as the scale falls. The divergence is what makes `emissionLaw K T` a
probability measure (`isProbabilityMeasure_emissionLaw`); without it the Sudakov factor stays
above its positive limit, and `emissionCdf K T` has no quantile function at all.

`hasLaw_emissionLaw_of_isQuantileFunction` is the sampling theorem, stated for an arbitrary
inverse of the distribution function through `EpsilonEridani.IsQuantileFunction`: an
implementation inverts the Sudakov factor in whatever closed form its kernel allows, which the
characterisation accepts without being told the formula. For a positive kernel with primitive `Γ`
the inverse is the sampler `Γ⁻¹(Γ T + log u)` (`isQuantileFunction_emissionCdf_of_hasDerivAt` and
`hasLaw_emissionLaw_of_hasDerivAt`, which take any right inverse of `Γ` below `Γ T`). For a
constant kernel of rate `r` this is `u ↦ T + log u / r` (`hasLaw_add_log_div_emissionLaw_const`).

The veto algorithm, which samples this same law through an overestimating kernel whose inverse is
available, is the subject of `EpsilonEridani.QFT.Shower.Sudakov`; the identity that makes it
unbiased is proved there, and the law of its output is not treated here.

## Main definitions

* `EpsilonEridani.QFT.Shower.emissionLaw`: the measure with the Sudakov density below the hard
  scale.
* `EpsilonEridani.QFT.Shower.emissionCdf`: its distribution function.

## Main results

* `EpsilonEridani.QFT.Shower.integral_Iic_mul_sudakov`: the Sudakov density integrates to the
  Sudakov factor, less its limit at `-∞`, on the scales below `x`.
* `EpsilonEridani.QFT.Shower.emissionLaw_Iic` and
  `EpsilonEridani.QFT.Shower.isProbabilityMeasure_emissionLaw`: the distribution function of
  `emissionLaw` is `emissionCdf`, and its total mass is one.
* `EpsilonEridani.QFT.Shower.cdf_emissionLaw`: `emissionCdf` is the distribution function of the
  law, in the sense of `ProbabilityTheory.cdf`.
* `EpsilonEridani.QFT.Shower.hasLaw_emissionLaw_of_isQuantileFunction`,
  `EpsilonEridani.QFT.Shower.hasLaw_emissionLaw_of_hasDerivAt` and
  `EpsilonEridani.QFT.Shower.hasLaw_add_log_div_emissionLaw_const`: the scale sampler draws from
  `emissionLaw`, for any inverse of its distribution function, for the sampler `Γ⁻¹(Γ T + log u)`
  of a kernel with primitive `Γ`, and for a constant kernel.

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

/-- The distribution function of `emissionLaw`: the Sudakov factor capped at `1`. For a
non-negative kernel this is the Sudakov factor below the hard scale, and `1` above it. -/
noncomputable def emissionCdf (K : ℝ → ℝ) (T : ℝ) (x : ℝ) : ℝ := min (sudakov K x T) 1

/-- The value of `emissionCdf` at every scale: the Sudakov factor capped at `1`. -/
theorem emissionCdf_apply (K : ℝ → ℝ) (T x : ℝ) : emissionCdf K T x = min (sudakov K x T) 1 :=
  (rfl)

/-- The Sudakov density is non-negative where the kernel is. -/
theorem mul_sudakov_nonneg {t : ℝ} (hKt : 0 ≤ K t) (T : ℝ) : 0 ≤ K t * sudakov K t T :=
  mul_nonneg hKt (sudakov_pos K t T).le

/-- The distribution function of `emissionLaw` is non-negative. -/
theorem emissionCdf_nonneg (K : ℝ → ℝ) (T x : ℝ) : 0 ≤ emissionCdf K T x := by
  rw [emissionCdf_apply]
  exact le_min (sudakov_pos K x T).le zero_le_one

/-- Where the kernel integrates non-negatively up to the hard scale, the distribution function of
`emissionLaw` is the Sudakov factor. -/
theorem emissionCdf_eq_sudakov_of_integral_nonneg (h : 0 ≤ ∫ s in x..T, K s) :
    emissionCdf K T x = sudakov K x T := by
  rw [emissionCdf_apply, min_eq_left (sudakov_le_one h)]

/-- Where the kernel integrates non-negatively from the hard scale, the distribution function of
`emissionLaw` is `1`. -/
theorem emissionCdf_eq_one_of_integral_nonneg (h : 0 ≤ ∫ s in T..x, K s) :
    emissionCdf K T x = 1 := by
  rw [emissionCdf_apply,
    min_eq_right (one_le_sudakov (by rw [intervalIntegral.integral_symm]; linarith))]

/-- The Sudakov density is continuous, for a continuous kernel. -/
@[fun_prop]
theorem continuous_mul_sudakov (hK : Continuous K) (T : ℝ) :
    Continuous fun t => K t * sudakov K t T := by
  fun_prop

/-- The Sudakov density is integrable on every left-infinite interval of scales, for a continuous
non-negative kernel. -/
theorem integrableOn_Iic_mul_sudakov (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t) (T x : ℝ) :
    IntegrableOn (fun t => K t * sudakov K t T) (Iic x) := by
  have hcont := continuous_mul_sudakov hK T
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (sudakov K x T) x
    (a := id) (l := atBot) (fun _ => hcont.integrableOn_Ioc) tendsto_id
    (Eventually.of_forall fun y => ?_)
  simp only [id_eq]
  have hnorm : ∫ s in y..x, ‖K s * sudakov K s T‖ = ∫ s in y..x, K s * sudakov K s T :=
    intervalIntegral.integral_congr fun s _ =>
      Real.norm_of_nonneg (mul_sudakov_nonneg (hK0 s) T)
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_sudakov (hK.intervalIntegrable _ _)
      (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt) (hcont.intervalIntegrable _ _)]
  linarith [sudakov_pos K y T]

/-- **The Sudakov density integrates to the Sudakov factor.** On the scales below `x`, the
integral of the Sudakov density is `sudakov K x T` less the limit `L` of the Sudakov factor at
`-∞`, by the fundamental theorem of calculus on the left-infinite interval of scales. -/
theorem integral_Iic_mul_sudakov (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t) {L : ℝ}
    (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (x : ℝ) :
    ∫ t in Iic x, K t * sudakov K t T = sudakov K x T - L :=
  integral_Iic_of_hasDerivAt_of_tendsto' (fun _ _ => hasDerivAt_sudakov
      (hK.intervalIntegrable _ _) (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt)
    (integrableOn_Iic_mul_sudakov hK hK0 T x) hL

/-- The mass `emissionLaw` gives to a measurable set, as a `lintegral` of the Sudakov density over
the part of that set below the hard scale. -/
theorem emissionLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    emissionLaw K T s = ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (K t * sudakov K t T) := by
  rw [emissionLaw, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- `emissionLaw` gives no mass above the hard scale: it sees only the part of a set below `T`. -/
theorem emissionLaw_inter_Iic {s : Set ℝ} (hs : MeasurableSet s) :
    emissionLaw K T s = emissionLaw K T (s ∩ Iic T) := by
  rw [emissionLaw_apply hs, emissionLaw_apply (hs.inter measurableSet_Iic), inter_assoc,
    inter_self]

/-- Below the hard scale, `emissionLaw` gives a left-infinite interval the Sudakov factor at its
end, less the limit `L` of the Sudakov factor at `-∞`. -/
theorem emissionLaw_Iic_of_le (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t) {L : ℝ}
    (hL : Tendsto (fun t => sudakov K t T) atBot (𝓝 L)) (hx : x ≤ T) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (sudakov K x T - L) := by
  rw [emissionLaw_apply measurableSet_Iic, Iic_inter_Iic, inf_eq_left.2 hx,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Iic_mul_sudakov hK hK0 T x)
      (Eventually.of_forall fun t => mul_sudakov_nonneg (hK0 t) T),
    integral_Iic_mul_sudakov hK hK0 hL x]

/-- `emissionLaw` gives no mass above the hard scale. -/
theorem emissionLaw_Iic_of_ge (hx : T ≤ x) :
    emissionLaw K T (Iic x) = emissionLaw K T (Iic T) := by
  rw [emissionLaw_inter_Iic measurableSet_Iic, Iic_inter_Iic, inf_eq_right.2 hx]

/-- **The distribution function of `emissionLaw` is `emissionCdf`**, at every scale: below the
hard scale it is the Sudakov factor, and above it the mass is exhausted. -/
theorem emissionLaw_Iic (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (x : ℝ) :
    emissionLaw K T (Iic x) = ENNReal.ofReal (emissionCdf K T x) := by
  have hL := tendsto_sudakov_atBot hdiv
  rcases le_or_gt x T with hx | hx
  · rw [emissionLaw_Iic_of_le hK hK0 hL hx, sub_zero,
      emissionCdf_eq_sudakov_of_integral_nonneg
        (intervalIntegral.integral_nonneg hx fun s _ => hK0 s)]
  · rw [emissionLaw_Iic_of_ge hx.le, emissionLaw_Iic_of_le hK hK0 hL le_rfl, sub_zero,
      sudakov_self,
      emissionCdf_eq_one_of_integral_nonneg
        (intervalIntegral.integral_nonneg hx.le fun s _ => hK0 s)]

/-- `emissionLaw` is a probability measure when the integrated kernel diverges as the scale
falls. -/
theorem isProbabilityMeasure_emissionLaw (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsProbabilityMeasure (emissionLaw K T) := by
  refine ⟨?_⟩
  rw [emissionLaw_inter_Iic MeasurableSet.univ, univ_inter,
    emissionLaw_Iic_of_le hK hK0 (tendsto_sudakov_atBot hdiv) le_rfl, sudakov_self,
    sub_zero, ENNReal.ofReal_one]

/-- The distribution function of `emissionLaw` is `emissionCdf`, in the sense of
`ProbabilityTheory.cdf`. -/
theorem cdf_emissionLaw (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    cdf (emissionLaw K T) = emissionCdf K T := by
  have := isProbabilityMeasure_emissionLaw hK hK0 hdiv
  funext x
  rw [cdf_eq_real, measureReal_def, emissionLaw_Iic hK hK0 hdiv x,
    ENNReal.toReal_ofReal (emissionCdf_nonneg K T x)]

/-- **The scale sampler draws from the Sudakov emission law.** Any inverse of the Sudakov
distribution function, applied to one uniform variate on `[0, 1]`, has law `emissionLaw K T`.

This is the specification of the scale-sampling step of a parton shower: the characterisation
`IsQuantileFunction` asks only that `q u` be the least scale whose Sudakov factor reaches `u`, so
an implementation may invert its own kernel in whatever closed form it has. -/
theorem hasLaw_emissionLaw_of_isQuantileFunction (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) {q : ℝ → ℝ}
    (h : IsQuantileFunction (emissionCdf K T) q) :
    HasLaw q (emissionLaw K T) (volume.restrict (Icc (0 : ℝ) 1)) :=
  have := isProbabilityMeasure_emissionLaw hK hK0 hdiv
  h.hasLaw (emissionLaw_Iic hK hK0 hdiv)

/-! ### A kernel with an invertible primitive

The scale sampler `Γ⁻¹(Γ T + log u)`: for a positive kernel `K` with primitive `Γ`, the integrated
kernel `∫_x^T K` is `Γ T - Γ x`, so the characterisation of a quantile function of `emissionCdf`
reduces to the monotonicity of `Γ`. Only a right inverse of `Γ` below `Γ T` is needed, since
`Γ T + log u < Γ T` for every variate `u` in the open unit interval. -/

variable {Γ g : ℝ → ℝ}

/-- **The scale sampler `Γ⁻¹(Γ T + log u)` inverts the Sudakov distribution function.** For a
positive kernel `K` with primitive `Γ`, and `g` a right inverse of `Γ` below `Γ T`,
`u ↦ g (Γ T + log u)` is a quantile function of `emissionCdf K T`. -/
theorem isQuantileFunction_emissionCdf_of_hasDerivAt (hK : ∀ a b, IntervalIntegrable K volume a b)
    (hK0 : ∀ t, 0 < K t) (hΓ : ∀ t, HasDerivAt Γ (K t) t) (hg : ∀ y < Γ T, Γ (g y) = y) :
    IsQuantileFunction (emissionCdf K T) (fun u => g (Γ T + Real.log u)) := by
  have hmono : StrictMono Γ := strictMono_of_hasDerivAt_pos hΓ hK0
  refine isQuantileFunction_iff.2 fun u hu x => ?_
  have hy : Γ T + Real.log u < Γ T := by linarith [Real.log_neg hu.1 hu.2]
  change g (Γ T + Real.log u) ≤ x ↔ _
  rw [← hmono.le_iff_le, hg _ hy, emissionCdf_apply, sudakov,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΓ t) (hK x T), neg_sub,
    le_min_iff, ← Real.log_le_iff_le_exp hu.1, and_iff_left hu.2.le]
  constructor <;> intro h <;> linarith

/-- **The scale sampler for a kernel with an invertible primitive.** For a continuous positive
kernel `K` with primitive `Γ`, and `g` a right inverse of `Γ` below `Γ T`, the sampler
`u ↦ g (Γ T + log u)` on `[0, 1]` with Lebesgue measure has law `emissionLaw K T`. The divergence
of the integrated kernel is not assumed: it follows from `Γ` taking every value below `Γ T`. -/
theorem hasLaw_emissionLaw_of_hasDerivAt (hK : Continuous K) (hK0 : ∀ t, 0 < K t)
    (hΓ : ∀ t, HasDerivAt Γ (K t) t) (hg : ∀ y < Γ T, Γ (g y) = y) :
    HasLaw (fun u => g (Γ T + Real.log u)) (emissionLaw K T) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmono : StrictMono Γ := strictMono_of_hasDerivAt_pos hΓ hK0
  have hbot : Tendsto Γ atBot atBot := tendsto_atBot_atBot.2 fun M =>
    ⟨g (min M (Γ T - 1)), fun s hs => (hmono.monotone hs).trans <| by
      rw [hg _ ((min_le_right _ _).trans_lt (by linarith))]
      exact min_le_left _ _⟩
  have hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop := by
    have h : (fun t => ∫ s in t..T, K s) = fun t => Γ T + -Γ t := funext fun t => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΓ s)
        (hK.intervalIntegrable t T), sub_eq_add_neg]
    rw [h]
    exact tendsto_atTop_add_const_left atBot (Γ T) (tendsto_neg_atBot_atTop.comp hbot)
  exact hasLaw_emissionLaw_of_isQuantileFunction hK (fun t => (hK0 t).le) hdiv
    (isQuantileFunction_emissionCdf_of_hasDerivAt (fun a b => hK.intervalIntegrable a b) hK0 hΓ hg)

/-! ### The constant kernel

The instance where every ingredient is in closed form: a constant emission rate `r`, with
primitive `Γ t = r * t`. The Sudakov factor is `exp (-(T - t) r)`
(`EpsilonEridani.QFT.Shower.sudakov_const`), so the sampler is `u ↦ T + log u / r` and
`emissionLaw` is the law of the hard scale less an exponential variate of rate `r`. -/

variable {r : ℝ}

/-- Below the hard scale, the distribution function of `emissionLaw` for a constant kernel of
non-negative rate `r` is `exp (-(T - x) r)`. -/
theorem emissionCdf_const (hr : 0 ≤ r) (hx : x ≤ T) :
    emissionCdf (fun _ => r) T x = Real.exp (-((T - x) * r)) := by
  rw [emissionCdf_eq_sudakov_of_integral_nonneg (intervalIntegral.integral_nonneg hx fun _ _ => hr),
    sudakov_const]

/-- The sampler `Γ⁻¹(Γ T + log u)` for the constant kernel, `Γ t = r * t`, is `T + log u / r`. -/
private theorem add_log_div_eq (hr : 0 < r) (T : ℝ) :
    (fun u => T + Real.log u / r) = fun u => (r * T + Real.log u) / r :=
  funext fun u => by rw [add_div, mul_div_cancel_left₀ T hr.ne']

/-- A constant kernel of rate `r` has the primitive `t ↦ r * t`. -/
private theorem hasDerivAt_const_mul (t : ℝ) : HasDerivAt (fun t => r * t) r t := by
  simpa using (hasDerivAt_id t).const_mul r

/-- `u ↦ T + log u / r` inverts the Sudakov distribution function of a constant kernel of rate
`r`: the case `Γ t = r * t` of `isQuantileFunction_emissionCdf_of_hasDerivAt`. -/
theorem isQuantileFunction_emissionCdf_const (hr : 0 < r) (T : ℝ) :
    IsQuantileFunction (emissionCdf (fun _ => r) T) (fun u => T + Real.log u / r) := by
  rw [add_log_div_eq hr T]
  exact isQuantileFunction_emissionCdf_of_hasDerivAt (Γ := fun t => r * t) (g := fun y => y / r)
    (fun _ _ => intervalIntegrable_const)
    (fun _ => hr) hasDerivAt_const_mul fun y _ => mul_div_cancel₀ y hr.ne'

/-- **The scale sampler for a constant kernel.** On `[0, 1]` with Lebesgue measure,
`u ↦ T + log u / r` has law `emissionLaw` of the constant kernel of rate `r`. -/
theorem hasLaw_add_log_div_emissionLaw_const (hr : 0 < r) (T : ℝ) :
    HasLaw (fun u => T + Real.log u / r) (emissionLaw (fun _ => r) T)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [add_log_div_eq hr T]
  exact hasLaw_emissionLaw_of_hasDerivAt (Γ := fun t => r * t) (g := fun y => y / r)
    continuous_const (fun _ => hr) hasDerivAt_const_mul fun y _ => mul_div_cancel₀ y hr.ne'

end Shower

end QFT

end EpsilonEridani
