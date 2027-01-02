/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.SlopeExtensions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Once-subtracted dispersion relations on the negative half-line

Let `f` be a real function that satisfies, for `t ≤ 0`, the once-subtracted dispersion relation

  `f t = f 0 + (t / π) ∫_{s > t₀} ρ(s) / (s (s - t)) dμ(s)`

with a threshold `t₀ ≥ 0`, a real spectral function `ρ` and a measure `μ` on the real line such that
`ρ(s) / s²` is integrable on the cut `(t₀, ∞)`. Form factors, as functions of a spacelike momentum
transfer `t`, are the main example. Lebesgue measure is the case of a spectral function in the usual
sense, and a point mass is the case of a single pole. The relation is a hypothesis here, and no
continuation of `f` to complex arguments is used.

The slope of `f` at zero, from the left, is then `π⁻¹ ∫_{s > t₀} ρ(s) / s² dμ(s)`. If `ρ` is
nonnegative, `f 0 - f (-x)` is a complete Bernstein function of `x ≥ 0`, with an explicit
representing measure, so `f` is nondecreasing on `(-∞, 0]` and all its derivatives are nonnegative
on `(-∞, 0)`.

## Main definitions

* `subtractedSpectralMeasure μ t₀ ρ`: the positive part of the measure `ρ(s) / (π s) dμ(s)` on the
  cut, pushed forward to `ℝ≥0` along `Real.toNNReal`.

## Main results

* `hasDerivWithinAt_zero_of_eq_add_integral`: the slope at zero.
* `representsCompleteBernstein_of_eq_add_integral`: the subtracted spectral measure represents
  `f 0 - f (-x)` when the spectral function is nonnegative.
* `isCompleteBernsteinFunction_of_eq_add_integral`, `iteratedDeriv_succ_nonneg_of_eq_add_integral`
  and `monotoneOn_of_eq_add_integral`: the consequences of a nonnegative spectral function.

Complete Bernstein functions and their representing measures are those of
`TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein`.

## References

* H. M. Nussenzveig, *Causality and Dispersion Relations*, Academic Press (1972), ch. 1.
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, 2nd ed.,
  De Gruyter (2012), ch. 6: complete Bernstein functions.
-/

public section

namespace EpsilonEridani

open Filter MeasureTheory Set Topology
open scoped NNReal

variable {μ : Measure ℝ} {t₀ : ℝ} {f ρ ρ' : ℝ → ℝ}

/-! ### The subtracted spectral measure -/

/-- The positive part of `ρ(s) / (π s) dμ(s)` on the cut `(t₀, ∞)`, pushed forward to `ℝ≥0` along
`Real.toNNReal`. For a nonnegative spectral function `ρ` and `0 ≤ t₀` it represents the subtracted
function `f 0 - f (-x)` (`representsCompleteBernstein_of_eq_add_integral`). Where the quotient
`ρ(s) / (π s)` is negative the density is replaced by `0`. The base measure `μ` is Lebesgue measure
for a spectral function in the usual sense. It may have atoms, such as the point mass of a single
pole.

For `0 ≤ t₀` the measure has no atom at zero (`subtractedSpectralMeasure_singleton_zero`). The
definition also admits a negative threshold, which the representing theorems never use. Then
`Real.toNNReal` collapses the part `(t₀, 0]` of the cut to the point `0`, whose mass is
`∫⁻ s in Ioc t₀ 0, ENNReal.ofReal (ρ s / (Real.pi * s)) ∂μ` by `subtractedSpectralMeasure_apply`.
In that case `0` is an atom exactly when this mass is positive. At `s < 0` the density is positive
where `ρ` is negative. -/
noncomputable def subtractedSpectralMeasure (μ : Measure ℝ) (t₀ : ℝ) (ρ : ℝ → ℝ) : Measure ℝ≥0 :=
  ((μ.restrict (Ioi t₀)).withDensity
    fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s))).map Real.toNNReal

theorem subtractedSpectralMeasure_def (μ : Measure ℝ) (t₀ : ℝ) (ρ : ℝ → ℝ) :
    subtractedSpectralMeasure μ t₀ ρ = ((μ.restrict (Ioi t₀)).withDensity
      fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s))).map Real.toNNReal := (rfl)

/-- The subtracted spectral measure of a measurable set is the integral of its density over the
points of the cut that `Real.toNNReal` maps into the set. -/
theorem subtractedSpectralMeasure_apply (μ : Measure ℝ) (t₀ : ℝ) (ρ : ℝ → ℝ) {S : Set ℝ≥0}
    (hS : MeasurableSet S) :
    subtractedSpectralMeasure μ t₀ ρ S = ∫⁻ s in Real.toNNReal ⁻¹' S ∩ Ioi t₀,
      ENNReal.ofReal (ρ s / (Real.pi * s)) ∂μ := by
  have hS' := measurable_real_toNNReal hS
  rw [subtractedSpectralMeasure_def, Measure.map_apply measurable_real_toNNReal hS,
    withDensity_apply _ hS', Measure.restrict_restrict hS']

/-- The subtracted spectral measure depends only on the spectral function on the cut, up to a null
set of the base measure. -/
theorem subtractedSpectralMeasure_congr
    (h : ∀ᵐ s ∂μ.restrict (Ioi t₀), ρ s = ρ' s) :
    subtractedSpectralMeasure μ t₀ ρ = subtractedSpectralMeasure μ t₀ ρ' := by
  rw [subtractedSpectralMeasure_def, subtractedSpectralMeasure_def]
  exact congrArg (Measure.map _) (withDensity_congr_ae (h.mono fun s hs ↦ by simp only [hs]))

/-- The subtracted spectral measure has no atom at zero when the threshold is nonnegative. -/
@[simp]
theorem subtractedSpectralMeasure_singleton_zero (ht₀ : 0 ≤ t₀) :
    subtractedSpectralMeasure μ t₀ ρ {0} = 0 := by
  have hempty : Real.toNNReal ⁻¹' {0} ∩ Ioi t₀ = ∅ := by
    ext s
    simpa using fun hs : s ≤ 0 ↦ hs.trans ht₀
  rw [subtractedSpectralMeasure_apply μ t₀ ρ (measurableSet_singleton 0), hempty,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Integration against the subtracted spectral measure is integration over the cut with the
positive part of `ρ(s) / (π s)` as weight. -/
theorem integral_subtractedSpectralMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s)))
      (μ.restrict (Ioi t₀)))
    {k : ℝ≥0 → E} (hk : AEStronglyMeasurable k (subtractedSpectralMeasure μ t₀ ρ)) :
    ∫ y, k y ∂subtractedSpectralMeasure μ t₀ ρ =
      ∫ s in Ioi t₀, max (ρ s / (Real.pi * s)) 0 • k s.toNNReal ∂μ := by
  rw [subtractedSpectralMeasure_def] at hk ⊢
  rw [integral_map (by fun_prop) hk, integral_withDensity_eq_integral_toReal_smul₀ hρ
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

/-- Where `ρ(s) / (π s)` is nonnegative on the cut, integration against the subtracted spectral
measure is integration over the cut with this weight. -/
theorem integral_subtractedSpectralMeasure_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hρ : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s)))
      (μ.restrict (Ioi t₀)))
    (hnn : ∀ᵐ s ∂μ.restrict (Ioi t₀), 0 ≤ ρ s / (Real.pi * s))
    {k : ℝ≥0 → E} (hk : AEStronglyMeasurable k (subtractedSpectralMeasure μ t₀ ρ)) :
    ∫ y, k y ∂subtractedSpectralMeasure μ t₀ ρ =
      ∫ s in Ioi t₀, (ρ s / (Real.pi * s)) • k s.toNNReal ∂μ := by
  rw [integral_subtractedSpectralMeasure hρ hk]
  exact integral_congr_ae (hnn.mono fun s hs ↦ by simp only [max_eq_left hs])

/-- The density of the subtracted spectral measure is measurable on the cut when `ρ(s) / s²` is
integrable there. -/
theorem aemeasurable_subtractedSpectralMeasure_density
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ) :
    AEMeasurable (fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s)))
      (μ.restrict (Ioi t₀)) := by
  refine ((hρ.aestronglyMeasurable.aemeasurable.mul
    (by fun_prop : Measurable fun s : ℝ ↦ s / Real.pi).aemeasurable).congr
      (ae_of_all _ fun s ↦ ?_)).ennreal_ofReal
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · simp only [Pi.mul_apply]
    field_simp

/-- The subtracted spectral measure satisfies the integrability condition of Stieltjes functions
when the threshold is nonnegative and `ρ(s) / s²` is integrable on the cut. -/
theorem integrable_stieltjesWeight_subtractedSpectralMeasure (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ) :
    Integrable TauCeti.stieltjesWeight (subtractedSpectralMeasure μ t₀ ρ) := by
  have hdm := aemeasurable_subtractedSpectralMeasure_density hρ
  rw [subtractedSpectralMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_iff_integrable_smul₀' hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Integrable.mono' (hρ.norm.const_mul Real.pi⁻¹)
    (hdm.ennreal_toReal.aestronglyMeasurable.smul
      (by fun_prop : Measurable _).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 < s := ht₀.trans_lt hs
  rw [ENNReal.toReal_ofReal', smul_eq_mul, Function.comp_apply, TauCeti.stieltjesWeight_apply,
    Real.coe_toNNReal s hs0.le, norm_mul, Real.norm_of_nonneg (le_max_right _ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + s)⁻¹)]
  calc max (ρ s / (Real.pi * s)) 0 * (1 + s)⁻¹ ≤ |ρ s / (Real.pi * s)| * s⁻¹ := by
        gcongr
        · exact max_le (le_abs_self _) (abs_nonneg _)
        · linarith
    _ = Real.pi⁻¹ * ‖ρ s / s ^ 2‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : 0 < Real.pi * s),
          abs_of_pos (by positivity : 0 < s ^ 2)]
        field_simp

/-! ### The slope at zero -/

/-- **The slope at zero from the subtracted dispersion relation.** Suppose that, for `t ≤ 0` near
zero, `f t = f 0 + (t / π) ∫_{s > t₀} ρ(s) / (s (s - t)) dμ(s)` with a real spectral function `ρ`,
and that `ρ(s) / s²` is integrable on the cut. Then `f` has the slope
`π⁻¹ ∫_{s > t₀} ρ(s) / s² dμ(s)` at zero within `(-∞, 0]`. No continuation of `f` to complex
arguments is assumed, and the threshold may be zero. -/
theorem hasDerivWithinAt_zero_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ)
    (hf : ∀ᶠ t in 𝓝[≤] 0,
      f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t)) ∂μ) :
    HasDerivWithinAt f (Real.pi⁻¹ * ∫ s in Ioi t₀, ρ s / s ^ 2 ∂μ) (Iic 0) 0 := by
  have hker : ∀ s t : ℝ, ρ s / (s * (s - t)) = ρ s / s ^ 2 * (s / (s - t)) := fun s t ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [div_mul_div_comm, sq, mul_assoc, mul_comm (ρ s), mul_div_mul_left _ _ hs]
  -- for `t ≤ 0 < s` the kernel is bounded by its value at `t = 0`
  have hcont : ContinuousWithinAt (fun t ↦ ∫ s in Ioi t₀, ρ s / (s * (s - t)) ∂μ) (Iic 0) 0 := by
    simp only [hker]
    refine continuousWithinAt_of_dominated (.of_forall fun t ↦ hρ.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun s : ℝ ↦ s / (s - t)).aestronglyMeasurable) ?_ hρ.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := ht₀.trans_lt hs
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg hs0.le (by linarith))]
      exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (by linarith) (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : s - 0 ≠ 0 := by simpa using (ht₀.trans_lt hs).ne'
      exact (continuousAt_const.mul (continuousAt_const.div (by fun_prop) hs0)).continuousWithinAt
  have key := (hcont.hasDerivWithinAt_sub_smul.const_mul Real.pi⁻¹).const_add (f 0)
  simp only [sub_zero, smul_eq_mul, ← mul_assoc, ← sq] at key
  exact key.congr_of_eventuallyEq hf (by simp)

/-! ### Nonnegative spectral functions -/

/-- **The representing measure of the subtracted function.** If `f` satisfies the once-subtracted
dispersion relation at `t ≤ 0` with a nonnegative spectral function `ρ`, then
`f 0 - f (-x) = ∫ x / (x + s) dν(s)` for `x ≥ 0`, where `ν` is the subtracted spectral measure
`ρ(s) / (π s) dμ(s)` on the cut. -/
theorem representsCompleteBernstein_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ) (hnn : 0 ≤ᵐ[μ.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t)) ∂μ) :
    TauCeti.RepresentsCompleteBernstein (subtractedSpectralMeasure μ t₀ ρ) 0 0
      fun x ↦ f 0 - f (-x) := by
  refine (TauCeti.representsCompleteBernstein_stieltjesBernsteinTransform
    (subtractedSpectralMeasure_singleton_zero ht₀)
    (integrable_stieltjesWeight_subtractedSpectralMeasure ht₀ hρ)).congr
      fun x (hx : 0 ≤ x) ↦ ?_
  have hnn' : ∀ᵐ s ∂μ.restrict (Ioi t₀), 0 ≤ ρ s / (Real.pi * s) := by
    filter_upwards [hnn, ae_restrict_mem measurableSet_Ioi] with s hs hst
    exact div_nonneg hs (mul_pos Real.pi_pos (ht₀.trans_lt hst)).le
  simp only [TauCeti.stieltjesBernsteinTransform_apply, NNReal.coe_zero, zero_mul, zero_add]
  rw [integral_subtractedSpectralMeasure_of_nonneg
      (aemeasurable_subtractedSpectralMeasure_density hρ) hnn'
      (by fun_prop : Measurable _).aestronglyMeasurable,
    hf _ (neg_nonpos.mpr hx), sub_add_cancel_left, mul_neg, neg_mul, neg_neg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := ht₀.trans_lt hs
  have hsQ : s + x ≠ 0 := by positivity
  simp only [Real.coe_toNNReal s hs0.le, sub_neg_eq_add, add_comm x s, smul_eq_mul]
  field_simp

/-- **Dispersion relations with a nonnegative spectral function.** The subtracted function
`f 0 - f (-x)` is a complete Bernstein function of `x = -t ≥ 0`. By
`TauCeti.IsCompleteBernsteinFunction.isBernsteinFunction` it is in particular nonnegative, and its
derivative in `x` is completely monotone for `x > 0`. In terms of `t` every derivative of `f` is
nonnegative at `t < 0` (`iteratedDeriv_succ_nonneg_of_eq_add_integral`). -/
theorem isCompleteBernsteinFunction_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ) (hnn : 0 ≤ᵐ[μ.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t)) ∂μ) :
    TauCeti.IsCompleteBernsteinFunction fun x ↦ f 0 - f (-x) :=
  TauCeti.isCompleteBernsteinFunction_iff.mpr
    ⟨0, 0, _, representsCompleteBernstein_of_eq_add_integral ht₀ hρ hnn hf⟩

/-- **The signs of the derivatives.** For a nonnegative spectral function every derivative of
`f` is nonnegative at `t < 0`. In terms of `x = -t` the successive derivatives of `f (-x)` alternate
in sign, starting with a nonpositive first derivative. -/
theorem iteratedDeriv_succ_nonneg_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ) (hnn : 0 ≤ᵐ[μ.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t)) ∂μ)
    (n : ℕ) {t : ℝ} (ht : t < 0) : 0 ≤ iteratedDeriv (n + 1) f t := by
  have key := (isCompleteBernsteinFunction_of_eq_add_integral ht₀ hρ hnn hf).isBernsteinFunction
    |>.deriv_isCompletelyMonotoneOnIoi.neg_one_pow_mul_iteratedDeriv_nonneg n (neg_pos.mpr ht)
  rw [← iteratedDeriv_succ', iteratedDeriv_const_sub n.succ_pos, iteratedDeriv_neg,
    iteratedDeriv_comp_neg, neg_neg, smul_eq_mul, pow_succ] at key
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination key + iteratedDeriv (n + 1) f t * hsq

/-- For a nonnegative spectral function `f` is nondecreasing on `(-∞, 0]`. -/
theorem monotoneOn_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀) μ) (hnn : 0 ≤ᵐ[μ.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t)) ∂μ) :
    MonotoneOn f (Iic 0) := fun t ht t' ht' htt' ↦ by
  have := (isCompleteBernsteinFunction_of_eq_add_integral ht₀ hρ hnn hf).isBernsteinFunction
    |>.monotoneOn (neg_nonneg.mpr ht') (neg_nonneg.mpr ht) (neg_le_neg htt')
  simp only [neg_neg] at this
  linarith

end EpsilonEridani
