/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.CutPlaneDiscMap
public import EpsilonEridani.QFT.Scattering.Amplitude.Dispersion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms

/-!
# Crossing-odd amplitudes and superconvergence

Let `a > 0`, and let `F` be holomorphic in the complex plane with the cuts `(-∞, -a]` and `[a, ∞)`,
real between the cuts, with the boundary value `A` on the right-hand cut from above and a finite
limit at the branch point `a`. Suppose `F` is odd, `F (-z) = -F z`, as a crossing-antisymmetric
amplitude is in a variable odd under crossing. If `F z` grows more slowly than `z` in the upper
half-plane, and `∫ₐ^∞ Im A(x) / x² dx` converges absolutely, then `F` satisfies a dispersion
relation without subtractions:

  `F w = (2/π) w ∫ₐ^∞ Im A(x) / (x² - w²) dx`.

If moreover `∫ₐ^∞ Im A(x) dx` converges absolutely, then `z F z` has a limit as `z → ∞` along the
imaginary axis, and this limit is `-(2/π) ∫ₐ^∞ Im A(x) dx`. The amplitude therefore falls faster
than `1/z` there if and only if the absorptive part satisfies the *superconvergence sum rule*
`∫ₐ^∞ Im A(x) dx = 0`. The coefficient of the `1/z` tail in this direction is thus not independent
of the absorptive part: it is fixed by the moment `∫ₐ^∞ Im A(x) dx`, and it is nonzero if and only
if superconvergence fails.

The analytic properties and the bound at infinity are **hypotheses, not results**, as for the
crossing-even amplitudes of `EpsilonEridani.QFT.Scattering.Amplitude.Dispersion`.

## Main definitions

* `IsOddDispersive a F A`: the hypotheses above on `F` and `A`, for the threshold `a`. The condition
  `a > 0` is not part of it, and is a separate hypothesis of the results that need it.

## Main results

* `IsOddDispersive.isEvenDispersive_mul`: `z F z` satisfies the hypotheses of the subtracted
  dispersion relation of a crossing-even amplitude.
* `IsOddDispersive.eq_mul_integral`: the unsubtracted dispersion relation, on the whole cut plane.
* `IsOddDispersive.eqOn_iff`: two amplitudes agree on the cut plane if and only if their absorptive
  parts agree on the cut.
* `IsOddDispersive.tendsto_mul_I`: the limit of `z F z` along the imaginary axis.
* `IsOddDispersive.tendsto_mul_I_zero_iff`: superconvergence is equivalent to the sum rule
  `∫ₐ^∞ Im A(x) dx = 0`.
* `isOddDispersive_cutPlaneDiscMap_pow`: the odd powers of `cutPlaneDiscMap a` satisfy the
  hypotheses.

## References

* V. de Alfaro, S. Fubini, G. Furlan, C. Rossetti, *Sum rules for strong interactions*,
  Phys. Lett. 21 (1966) 576.
* R. J. Eden, P. V. Landshoff, D. I. Olive, J. C. Polkinghorne, *The Analytic S-Matrix*, Cambridge
  University Press (1966), ch. 1.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Amplitude

open Bornology Complex Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

variable {a : ℝ} {F G : ℂ → ℂ} {A B : ℝ → ℂ} {w z : ℂ}

/-- The hypotheses on a crossing-odd amplitude with the threshold `a` in the unsubtracted dispersion
relation. The relation also requires `a > 0`, which is not a field of this structure but a separate
hypothesis of `IsOddDispersive.eq_mul_integral`: for `a ≤ 0` the cuts cover the real line, and the
fields do not imply the relation.

The function `F` is holomorphic outside the cuts `(-∞, -a]` and `[a, ∞)`, with the boundary value
`A` on the right-hand cut from above, including the branch point. It is odd, real between the cuts
and `o(z)` at infinity in the upper half-plane, and `Im A(x) / x²` is integrable on the cut. For a
scattering amplitude these are assumptions. -/
structure IsOddDispersive (a : ℝ) (F : ℂ → ℂ) (A : ℝ → ℂ) : Prop
    extends IsCutPlaneContinuation (-a) a F A where
  /-- The amplitude is odd under crossing, `F (-z) = -F z`. -/
  crossing : IsCrossingRelated 0 (-a) a F (-F)
  /-- The amplitude is real between the cuts. -/
  im_eq_zero : ∀ x ∈ Ioo (-a) a, (F x).im = 0
  /-- The amplitude has a finite limit at the branch point. This excludes a pole there. -/
  tendsto_branchPoint : Tendsto F (𝓝[upperHalfPlaneSet] (a : ℂ)) (𝓝 (A a))
  /-- The amplitude grows more slowly than `z` in the upper half-plane. -/
  tendsto_div : Tendsto (fun z ↦ F z / z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)
  /-- The dispersion integral converges. -/
  integrableOn : IntegrableOn (fun x ↦ (A x).im / x ^ 2) (Ioi a)

namespace IsOddDispersive

/-! ### Closure properties -/

/-- The continuation matters only on the cut plane, and the amplitude only on the closed right-hand
cut, including the branch point. -/
theorem congr (hF : IsOddDispersive a F A) (hFG : EqOn G F (cutPlane (-a) a))
    (hAB : EqOn B A (Ici a)) : IsOddDispersive a G B where
  toIsCutPlaneContinuation := hF.toIsCutPlaneContinuation.congr hFG (hAB.mono Ioi_subset_Ici_self)
  crossing := hF.crossing.congr hFG fun z hz ↦ by simp [hFG (by simpa using hz : z ∈ _)]
  im_eq_zero x hx := by rw [hFG (ofReal_mem_cutPlane.mpr hx), hF.im_eq_zero x hx]
  tendsto_branchPoint := hAB self_mem_Ici ▸ hF.tendsto_branchPoint.congr'
    ((hFG.mono upperHalfPlaneSet_subset_cutPlane).symm.eventuallyEq_of_mem self_mem_nhdsWithin)
  tendsto_div := hF.tendsto_div.congr' (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [hFG (upperHalfPlaneSet_subset_cutPlane hz)])
  integrableOn := hF.integrableOn.congr_fun
    (fun x hx ↦ by simp only [hAB (Ioi_subset_Ici_self hx)]) measurableSet_Ioi

/-- The hypotheses are additive in the amplitude. -/
theorem add (hF : IsOddDispersive a F A) (hG : IsOddDispersive a G B) :
    IsOddDispersive a (F + G) (A + B) where
  toIsCutPlaneContinuation := hF.toIsCutPlaneContinuation.add hG.toIsCutPlaneContinuation
  crossing := by simpa only [neg_add] using hF.crossing.add hG.crossing
  im_eq_zero x hx := by simp [hF.im_eq_zero x hx, hG.im_eq_zero x hx]
  tendsto_branchPoint := hF.tendsto_branchPoint.add hG.tendsto_branchPoint
  tendsto_div := by simpa [add_div] using hF.tendsto_div.add hG.tendsto_div
  integrableOn := (hF.integrableOn.add hG.integrableOn).congr
    (ae_of_all _ fun x ↦ by simp [add_div])

/-- The hypotheses are preserved by a real factor. A complex one spoils the reality between the
cuts. -/
theorem const_smul (hF : IsOddDispersive a F A) (c : ℝ) :
    IsOddDispersive a ((c : ℂ) • F) ((c : ℂ) • A) where
  toIsCutPlaneContinuation := hF.toIsCutPlaneContinuation.const_smul c
  crossing := by simpa only [smul_neg] using hF.crossing.const_smul c
  im_eq_zero x hx := by simp [hF.im_eq_zero x hx]
  tendsto_branchPoint := hF.tendsto_branchPoint.const_smul (c : ℂ)
  tendsto_div := by simpa [mul_div_assoc] using hF.tendsto_div.const_mul (c : ℂ)
  integrableOn := (hF.integrableOn.const_mul c).congr
    (ae_of_all _ fun x ↦ by simp [mul_div_assoc])

/-- The hypotheses are preserved by the difference of two amplitudes. -/
theorem sub (hF : IsOddDispersive a F A) (hG : IsOddDispersive a G B) :
    IsOddDispersive a (F - G) (A - B) := by
  simpa [sub_eq_add_neg] using hF.add (hG.const_smul (-1))

variable (h : IsOddDispersive a F A)
include h

/-- An amplitude odd under crossing takes opposite values at `z` and `-z`. -/
theorem apply_neg (hz : z ∈ cutPlane (-a) a) : F (-z) = -F z := by
  simpa [neg_eq_iff_eq_neg] using isCrossingRelated_iff.mp h.crossing z hz

/-- An amplitude odd under crossing vanishes at the origin, which lies between the cuts for
`a > 0`. -/
theorem apply_zero (ha : 0 < a) : F 0 = 0 := by
  simpa [self_eq_neg] using h.apply_neg (zero_mem_cutPlane.mpr ⟨neg_lt_zero.mpr ha, ha⟩)

/-! ### The dispersion relation -/

/-- For a crossing-odd amplitude `F`, the amplitude `z F z` is crossing-even and `o(z²)`, and
satisfies the hypotheses of the subtracted dispersion relation. -/
theorem isEvenDispersive_mul : IsEvenDispersive a (fun z ↦ z * F z) (fun x ↦ x * A x) where
  differentiableOn := differentiableOn_id.mul h.differentiableOn
  tendsto x hx := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (h.tendsto x hx)
  crossing := isCrossingRelated_iff.mpr fun z hz ↦ by simp [h.apply_neg hz]
  im_eq_zero x hx := by simp [h.im_eq_zero x hx]
  tendsto_branchPoint :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul h.tendsto_branchPoint
  tendsto_div_sq := h.tendsto_div.congr' (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    field_simp)
  integrableOn := h.integrableOn.congr (ae_of_all _ fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp only [im_ofReal_mul]
      field_simp)

/-- **The unsubtracted dispersion relation.** For a threshold `a > 0`, a crossing-odd amplitude is
`F w = (2/π) w ∫ₐ^∞ Im A(x) / (x² - w²) dx` outside the cuts: the absorptive part determines the
amplitude. -/
theorem eq_mul_integral (ha : 0 < a) (hw : w ∈ cutPlane (-a) a) :
    F w = 2 / Real.pi * w * ∫ x in Ioi a, ((A x).im : ℂ) / (x ^ 2 - w ^ 2) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [h.apply_zero ha]
  have key := h.isEvenDispersive_mul.eq_add_integral ha hw
  rw [zero_mul, zero_add, setIntegral_congr_fun (g := fun x : ℝ ↦ ((A x).im : ℂ) / (x ^ 2 - w ^ 2))
    measurableSet_Ioi fun x (hx : a < x) ↦ by
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans hx).ne'
      simp only [im_ofReal_mul, ofReal_mul, mul_div_mul_left _ _ hx0]] at key
  refine mul_left_cancel₀ hw0 ?_
  linear_combination key

/-- **Uniqueness of the spectral representation.** Two crossing-odd amplitudes with the same
threshold `a > 0` agree outside the cuts if and only if their absorptive parts agree on the cut. -/
theorem eqOn_iff (h' : IsOddDispersive a G B) (ha : 0 < a) :
    EqOn F G (cutPlane (-a) a) ↔ ∀ x, a < x → (A x).im = (B x).im := by
  have key := h.isEvenDispersive_mul.forall_sub_apply_zero_eq_iff h'.isEvenDispersive_mul ha
  simp only [zero_mul, sub_zero, im_ofReal_mul] at key
  refine Iff.trans ⟨fun heq w hw ↦ by rw [heq hw], fun heq w hw ↦ ?_⟩ (key.trans
    (forall₂_congr fun x hx ↦ mul_right_inj' (ha.trans hx).ne'))
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [h.apply_zero ha, h'.apply_zero ha]
  · exact mul_left_cancel₀ hw0 (heq w hw)

/-! ### Superconvergence -/

/-- **The leading behaviour at infinity.** If `a > 0` and the absorptive part is integrable on the
cut, then `z F z` tends to `-(2/π) ∫ₐ^∞ Im A(x) dx` as `z → ∞` along the imaginary axis. -/
theorem tendsto_mul_I (ha : 0 < a) (hA : IntegrableOn (fun x ↦ (A x).im) (Ioi a)) :
    Tendsto (fun t : ℝ ↦ (t * I) * F (t * I)) atTop
      (𝓝 ((-(2 / Real.pi) * ∫ x in Ioi a, (A x).im : ℝ) : ℂ)) := by
  -- the weight `t² / (x² + t²)` is at most one and tends to one
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x in Ioi a, (A x).im * (t ^ 2 / (x ^ 2 + t ^ 2))) atTop
      (𝓝 (∫ x in Ioi a, (A x).im)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hA.norm ?_
    · exact .of_forall fun t ↦ hA.aestronglyMeasurable.mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · refine .of_forall fun t ↦ ae_of_all _ fun x ↦ ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
    · exact ae_of_all _ fun x ↦ by
        simpa using (Real.tendsto_sq_div_sq_add_sq_atTop x).const_mul (A x).im
  refine ((continuous_ofReal.tendsto _).comp (hlim.const_mul (-(2 / Real.pi)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hmem : (t * I : ℂ) ∈ cutPlane (-a) a := mem_cutPlane.mpr (Or.inl (by simpa using ht.ne'))
  have hint : ((∫ x in Ioi a, (A x).im * (t ^ 2 / (x ^ 2 + t ^ 2)) : ℝ) : ℂ) =
      t ^ 2 * ∫ x in Ioi a, ((A x).im : ℂ) / (x ^ 2 - (t * I) ^ 2) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [mul_pow, I_sq]
    push_cast
    ring
  rw [h.eq_mul_integral ha hmem, Function.comp_apply, ofReal_mul, hint]
  push_cast
  linear_combination (-(2 / Real.pi * t ^ 2 *
    ∫ x in Ioi a, ((A x).im : ℂ) / (x ^ 2 - (t * I) ^ 2)) : ℂ) * I_sq

/-- **The superconvergence sum rule.** For a crossing-odd amplitude with a threshold `a > 0` and an
absorptive part integrable on the cut, `z F z` tends to zero along the imaginary axis if and only if
`∫ₐ^∞ Im A(x) dx = 0`. -/
theorem tendsto_mul_I_zero_iff (ha : 0 < a) (hA : IntegrableOn (fun x ↦ (A x).im) (Ioi a)) :
    Tendsto (fun t : ℝ ↦ (t * I) * F (t * I)) atTop (𝓝 0) ↔ ∫ x in Ioi a, (A x).im = 0 := by
  have hlim := h.tendsto_mul_I ha hA
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simpa [h0] using hlim⟩
  simpa [Real.pi_ne_zero] using tendsto_nhds_unique hlim h0

end IsOddDispersive

/-! ### Amplitudes with these properties -/

/-- **Bounded crossing-odd amplitudes.** For `a > 0` the odd powers of `cutPlaneDiscMap a` satisfy
the hypotheses of the unsubtracted dispersion relation. On the cut they are `e^{inθ}` with
`cos θ = a / x`. -/
theorem isOddDispersive_cutPlaneDiscMap_pow (ha : 0 < a) {n : ℕ} (hn : Odd n) :
    IsOddDispersive a (fun z ↦ cutPlaneDiscMap a z ^ n)
      fun x ↦ ((a + √(x ^ 2 - a ^ 2) * I) / x : ℂ) ^ n := by
  have hcont : IsCutPlaneContinuation (-a) a (fun z ↦ cutPlaneDiscMap a z ^ n)
      fun x ↦ ((a + √(x ^ 2 - a ^ 2) * I) / x : ℂ) ^ n := by
    exact ⟨DifferentiableOn.pow (fun z hz ↦ (differentiableAt_cutPlaneDiscMap ha
      (sq_sub_sq_mem_slitPlane ha hz)).differentiableWithinAt) n,
      fun x hx ↦ (tendsto_cutPlaneDiscMap ha hx.le).pow n⟩
  have hle : ∀ z, ‖cutPlaneDiscMap a z ^ n‖ ≤ 1 := fun z ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_cutPlaneDiscMap_le_one ha z)
  refine ⟨hcont, isCrossingRelated_iff.mpr fun z _ ↦ by simp [hn.neg_pow], fun x hx ↦ ?_,
    (tendsto_cutPlaneDiscMap ha le_rfl).pow n, ?_, ?_⟩
  · have hr : 0 ≤ a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hreal : cutPlaneDiscMap a x = ((x / (a + √(a ^ 2 - x ^ 2)) : ℝ) : ℂ) := by
      rw [cutPlaneDiscMap_def, ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, sqrt_ofReal_of_nonneg hr]
      push_cast
      rfl
    rw [hreal, ← ofReal_pow, ofReal_im]
  · refine (squeeze_zero_norm (fun z ↦ ?_)
      (tendsto_norm_cobounded_atTop.inv_tendsto_atTop)).mono_left inf_le_left
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hle z)
  · have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi a) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) ha
    refine hdom.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuous_im.comp_continuousOn hcont.continuousOn_amplitude).div (by fun_prop)
        fun x hx ↦ pow_ne_zero 2 (ha.trans hx).ne'
    · have hx0 : 0 < x := ha.trans hx
      have := Real.nhdsWithin_upperHalfPlaneSet_neBot x
      have hA : ‖((a + √(x ^ 2 - a ^ 2) * I) / x : ℂ) ^ n‖ ≤ 1 :=
        le_of_tendsto (hcont.tendsto x hx).norm (.of_forall hle)
      rw [norm_div, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hx0.le,
        Real.rpow_neg hx0.le, Real.rpow_two, div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) ((abs_im_le_norm _).trans hA)

end EpsilonEridani.QFT.Scattering.Amplitude
