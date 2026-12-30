/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Dispersion
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Cpow
import EpsilonEridani.Mathematics.Analysis.Asymptotics.Cocompact
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Crossing-odd amplitudes and superconvergence

Let `F` be holomorphic in the complex plane with the cuts `(-∞, -a]` and `[a, ∞)`, real between the
cuts, with the boundary value `A` on the right-hand cut from above and a finite limit at the branch
point `a`. Suppose `F` is odd, `F (-z) = -F z`, as a crossing-antisymmetric amplitude is in a
variable odd under crossing. If `F z` grows more slowly than `z` in the upper half-plane, and
`∫ₐ^∞ Im A(x) / x² dx` converges absolutely, then `F` satisfies a dispersion relation without
subtractions:

  `F w = (2/π) w ∫ₐ^∞ Im A(x) / (x² - w²) dx`.

If moreover `∫ₐ^∞ Im A(x) dx` converges absolutely, then `z F z` has a limit as `z → ∞` along the
imaginary axis, and this limit is `-(2/π) ∫ₐ^∞ Im A(x) dx`. The amplitude therefore falls faster
than `1/z` there if and only if the absorptive part satisfies the *superconvergence sum rule*
`∫ₐ^∞ Im A(x) dx = 0`. A term `c / z` in the asymptotic behaviour, with real `c`, has no absorptive
part. In Regge theory it is a fixed pole at angular momentum `J = 0`, and it is what violates the
sum rule.

The analytic properties and the bound at infinity are **hypotheses, not results**, as for the
crossing-even amplitudes of `EpsilonEridani.QFT.Scattering.Amplitude.Dispersion`.

## Main definitions

* `IsOddDispersive a F A`: the hypotheses above, for the threshold `a`.
* `cutPlaneDiscMap a`: the function `z / (a + √(a² - z²))`, which maps the cut plane into the closed
  unit disc.

## Main results

* `IsOddDispersive.isEvenDispersive_mul`: `z F z` satisfies the hypotheses of the subtracted
  dispersion relation of a crossing-even amplitude.
* `IsOddDispersive.eq_mul_integral`: the unsubtracted dispersion relation, on the whole cut plane.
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

/-- The hypotheses of the unsubtracted dispersion relation for a crossing-odd amplitude with the
threshold `a`. The function `F` is holomorphic outside the cuts `(-∞, -a]` and `[a, ∞)`, with the
boundary value `A` on the right-hand cut from above, including the branch point. It is odd, real
between the cuts and `o(z)` at infinity in the upper half-plane, and `Im A(x) / x²` is integrable
on the cut. For a scattering amplitude these are assumptions. -/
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

/-- An amplitude odd under crossing vanishes at the origin. -/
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

/-- **The unsubtracted dispersion relation.** Outside the cuts, a crossing-odd amplitude is
`F w = (2/π) w ∫ₐ^∞ Im A(x) / (x² - w²) dx`: the absorptive part determines the amplitude. -/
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

/-! ### Superconvergence -/

/-- **The leading behaviour at infinity.** If the absorptive part is integrable on the cut, then
`z F z` tends to `-(2/π) ∫ₐ^∞ Im A(x) dx` as `z → ∞` along the imaginary axis. -/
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
    · refine ae_of_all _ fun x ↦ ?_
      have hinv : Tendsto (fun t : ℝ ↦ x ^ 2 / (x ^ 2 + t ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
      have := (hinv.const_sub 1).const_mul (A x).im
      rw [sub_zero, mul_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      field_simp
      ring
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

/-- **The superconvergence sum rule.** For a crossing-odd amplitude with an absorptive part
integrable on the cut, `z F z` tends to zero along the imaginary axis if and only if
`∫ₐ^∞ Im A(x) dx = 0`. -/
theorem tendsto_mul_I_zero_iff (ha : 0 < a) (hA : IntegrableOn (fun x ↦ (A x).im) (Ioi a)) :
    Tendsto (fun t : ℝ ↦ (t * I) * F (t * I)) atTop (𝓝 0) ↔ ∫ x in Ioi a, (A x).im = 0 := by
  have hlim := h.tendsto_mul_I ha hA
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simpa [h0] using hlim⟩
  simpa [Real.pi_ne_zero] using tendsto_nhds_unique hlim h0

end IsOddDispersive

/-! ### Amplitudes with these properties -/

/-- The function `z / (a + √(a² - z²))`, with the principal square root. For `a > 0` it is
holomorphic on the plane with the cuts `(-∞, -a]` and `[a, ∞)`, where it is bounded by one
(`norm_cutPlaneDiscMap_le_one`), and it takes a point `x` of the right-hand cut, approached from
above, to the point `e^{iθ}` of the unit circle with `cos θ = a / x`. -/
def cutPlaneDiscMap (a : ℝ) (z : ℂ) : ℂ := z / (a + (a ^ 2 - z ^ 2) ^ (2⁻¹ : ℂ))

theorem cutPlaneDiscMap_def (a : ℝ) (z : ℂ) :
    cutPlaneDiscMap a z = z / (a + (a ^ 2 - z ^ 2) ^ (2⁻¹ : ℂ)) := (rfl)

@[simp]
theorem cutPlaneDiscMap_neg (a : ℝ) (z : ℂ) : cutPlaneDiscMap a (-z) = -cutPlaneDiscMap a z := by
  simp [cutPlaneDiscMap_def, neg_div]

private theorem re_cpow_inv_two_nonneg (z : ℂ) : 0 ≤ (z ^ (2⁻¹ : ℂ)).re := by
  rw [cpow_inv_two_re]
  positivity

private theorem ofReal_add_cpow_inv_two_ne_zero (ha : 0 < a) (z : ℂ) :
    (a + z ^ (2⁻¹ : ℂ) : ℂ) ≠ 0 := fun h ↦ by
  have := congrArg re h
  rw [add_re, ofReal_re, zero_re] at this
  linarith [re_cpow_inv_two_nonneg z]

/-- The quadratic equation that inverts `cutPlaneDiscMap a`: `z (1 + h²) = 2 a h` for
`h = cutPlaneDiscMap a z`. -/
theorem mul_one_add_cutPlaneDiscMap_sq (ha : 0 < a) (z : ℂ) :
    z * (1 + cutPlaneDiscMap a z ^ 2) = 2 * a * cutPlaneDiscMap a z := by
  have hne := ofReal_add_cpow_inv_two_ne_zero ha (a ^ 2 - z ^ 2)
  have hsq : ((a ^ 2 - z ^ 2 : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = a ^ 2 - z ^ 2 := cpow_ofNat_inv_pow _ 2
  rw [cutPlaneDiscMap_def]
  generalize (a ^ 2 - z ^ 2 : ℂ) ^ (2⁻¹ : ℂ) = s at hne hsq ⊢
  field_simp
  linear_combination z * hsq

theorem norm_cutPlaneDiscMap_le_one (ha : 0 < a) (z : ℂ) : ‖cutPlaneDiscMap a z‖ ≤ 1 := by
  set s : ℂ := (a ^ 2 - z ^ 2) ^ (2⁻¹ : ℂ) with hs
  have hsq : s ^ 2 = a ^ 2 - z ^ 2 := cpow_ofNat_inv_pow _ 2
  have hre : 0 ≤ s.re := re_cpow_inv_two_nonneg _
  -- `z² = (a - s) (a + s)`, and `a + s` is the larger factor because `Re s ≥ 0`
  have hle : ‖(a - s : ℂ)‖ ≤ ‖(a + s : ℂ)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, add_re, sub_im, add_im, ofReal_re,
      ofReal_im]
    nlinarith [mul_nonneg ha.le hre]
  have hz : ‖z‖ ^ 2 = ‖(a - s : ℂ)‖ * ‖(a + s : ℂ)‖ := by
    rw [← norm_pow, ← norm_mul]
    congr 1
    linear_combination hsq
  rw [cutPlaneDiscMap_def, ← hs, norm_div]
  refine div_le_one_of_le₀ ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) (norm_nonneg _)
  rw [hz, sq]
  gcongr

/-- The boundary value of `√(a² - z²)` on the right-hand cut from above. -/
private theorem tendsto_sq_sub_sq_cpow (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    Tendsto (fun z : ℂ ↦ (a ^ 2 - z ^ 2 : ℂ) ^ (2⁻¹ : ℂ)) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 (-(√(x ^ 2 - a ^ 2) * I))) := by
  have hr : 0 ≤ x ^ 2 - a ^ 2 := sub_nonneg.mpr (by gcongr)
  -- squaring maps the upper half-plane near `x` to the upper half-plane near `x²`
  have hmap : Tendsto (fun z : ℂ ↦ z ^ 2) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝[upperHalfPlaneSet] ((x ^ 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · rw [ofReal_pow]
      exact (continuous_pow 2).tendsto _
    · filter_upwards [self_mem_nhdsWithin, tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_re.tendsto (x : ℂ)) |>.eventually_const_lt (ha.trans_le hx)] with z hz hz'
      rw [sq, mul_im]
      positivity
  have hexp : exp (-(Real.pi * I * 2⁻¹)) = -I := by
    rw [show -(Real.pi * I * 2⁻¹ : ℂ) = -(Real.pi / 2 * I) by ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  have := (tendsto_ofReal_sub_cpow (x := x ^ 2) (c := a ^ 2) (α := 2⁻¹)
    (Or.inr (by norm_num))).comp hmap
  convert this using 2
  · simp
  · rw [hexp, ← ofReal_sub, Real.sqrt_eq_rpow, ofReal_cpow hr]
    push_cast
    ring_nf

/-- The boundary value of `cutPlaneDiscMap a` on the right-hand cut from above, including the branch
point. -/
theorem tendsto_cutPlaneDiscMap (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    Tendsto (cutPlaneDiscMap a) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 ((a + √(x ^ 2 - a ^ 2) * I) / x)) := by
  have hr2 : (√(x ^ 2 - a ^ 2) : ℂ) ^ 2 = x ^ 2 - a ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (by gcongr))]
    push_cast
    ring
  have hne : (a + -(√(x ^ 2 - a ^ 2) * I) : ℂ) ≠ 0 := fun h ↦ ha.ne' (by
    simpa using congrArg re h)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans_le hx).ne'
  have hval : (x : ℂ) / (a + -(√(x ^ 2 - a ^ 2) * I)) = (a + √(x ^ 2 - a ^ 2) * I) / x := by
    rw [div_eq_div_iff hne hx0]
    linear_combination -hr2 + (√(x ^ 2 - a ^ 2) : ℂ) ^ 2 * I_sq
  rw [← hval]
  exact ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div
    ((tendsto_sq_sub_sq_cpow ha hx).const_add _) hne).congr fun z ↦ (cutPlaneDiscMap_def a z).symm

private theorem sq_sub_sq_mem_slitPlane (hz : z ∈ cutPlane (-a) a) :
    (a ^ 2 - z ^ 2 : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have hre : (a ^ 2 - z ^ 2 : ℂ).re = a ^ 2 - z.re ^ 2 + z.im ^ 2 := by
    simp [sq, ← ofReal_mul]
    ring
  have him : (a ^ 2 - z ^ 2 : ℂ).im = -(2 * (z.re * z.im)) := by
    simp [sq, ← ofReal_mul]
    ring
  rw [hre, him]
  rcases eq_or_ne z.im 0 with h0 | h0
  · have hz' : z.re ∈ Ioo (-a) a := (mem_cutPlane.mp hz).resolve_left (not_not.mpr h0)
    exact Or.inl (by nlinarith [hz'.1, hz'.2])
  · rcases eq_or_ne z.re 0 with h1 | h1
    · exact Or.inl (by rw [h1]; nlinarith [sq_pos_of_ne_zero h0, sq_nonneg a])
    · exact Or.inr (by simp [h0, h1])

/-- **Bounded crossing-odd amplitudes.** The odd powers of `cutPlaneDiscMap a` satisfy the
hypotheses of the unsubtracted dispersion relation. On the cut they are `e^{inθ}` with
`cos θ = a / x`. -/
theorem isOddDispersive_cutPlaneDiscMap_pow (ha : 0 < a) {n : ℕ} (hn : Odd n) :
    IsOddDispersive a (fun z ↦ cutPlaneDiscMap a z ^ n)
      fun x ↦ ((a + √(x ^ 2 - a ^ 2) * I) / x : ℂ) ^ n := by
  have hcont : IsCutPlaneContinuation (-a) a (fun z ↦ cutPlaneDiscMap a z ^ n)
      fun x ↦ ((a + √(x ^ 2 - a ^ 2) * I) / x : ℂ) ^ n := by
    refine ⟨DifferentiableOn.pow ?_ n, fun x hx ↦ (tendsto_cutPlaneDiscMap ha hx.le).pow n⟩
    have hsqrt : DifferentiableOn ℂ (fun z : ℂ ↦ (a ^ 2 - z ^ 2 : ℂ) ^ (2⁻¹ : ℂ))
        (cutPlane (-a) a) :=
      ((differentiableOn_const _).sub (differentiableOn_pow 2)).cpow_const
        fun _ ↦ sq_sub_sq_mem_slitPlane
    exact (differentiableOn_id.div (hsqrt.const_add _)
      fun z _ ↦ ofReal_add_cpow_inv_two_ne_zero ha _).congr fun z _ ↦ cutPlaneDiscMap_def a z
  have hle : ∀ z, ‖cutPlaneDiscMap a z ^ n‖ ≤ 1 := fun z ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_cutPlaneDiscMap_le_one ha z)
  refine ⟨hcont, isCrossingRelated_iff.mpr fun z _ ↦ by simp [hn.neg_pow], fun x hx ↦ ?_,
    (tendsto_cutPlaneDiscMap ha le_rfl).pow n, ?_, ?_⟩
  · have hr : 0 ≤ a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hreal : cutPlaneDiscMap a x = ((x / (a + (a ^ 2 - x ^ 2) ^ (2⁻¹ : ℝ)) : ℝ) : ℂ) := by
      rw [cutPlaneDiscMap_def]
      push_cast [ofReal_cpow hr]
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
