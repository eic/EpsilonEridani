/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Analyticity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Cpow
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Dispersion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Basic.Complex.OfRealSub

/-!
# The subtracted dispersion relation of a crossing-even amplitude

Let `F` be holomorphic in the complex plane with the cuts `(-∞, -a]` and `[a, ∞)`, with the boundary
value `A` on the right-hand cut from above. Suppose `F` is real between the cuts, and even,
`F (-z) = F z`, as a crossing-symmetric amplitude is in a variable odd under crossing. If `F z`
grows more slowly than `z²` in the upper half-plane, then the absorptive part `Im A` determines `F`
up to the constant `F 0`:

  `F w = F 0 + (2/π) w² ∫ₐ^∞ Im A(x) / (x (x² - w²)) dx`.

One constant suffices for a growth just below `z²` because an even function has no linear term. The
expansion in powers of `w` has the coefficients `(2/π) ∫ₐ^∞ Im A(x) / x^(n+1) dx` for even `n ≥ 2`.

The analytic properties and the bound at infinity are **hypotheses, not results**, as in
`EpsilonEridani.QFT.Scattering.Amplitude.Analyticity`. The dispersion relation is derived from them
by Cauchy's formula on a box in the upper half-plane.

## Main definitions

* `IsEvenDispersive a F A`: the hypotheses above, for the threshold `a`.

## Main results

* `IsEvenDispersive.eq_add_integral`: the subtracted dispersion relation, on the whole cut plane.
* `IsEvenDispersive.hasSum_sub_apply_zero`: its expansion in powers of `w` for `|w| < a`.
* `IsEvenDispersive.forall_sub_apply_zero_eq_iff`: two amplitudes agree up to their constants
  exactly when their absorptive parts agree on the cut.
* `IsEvenDispersive.iteratedDeriv_apply_zero`: the derivatives of `F` at the origin of even order
  `n ≥ 2` as integrals of the absorptive part. Those of odd order vanish
  (`IsEvenDispersive.iteratedDeriv_apply_zero_of_odd`).
* `isEvenDispersive_twoCutPowerAmplitude`: the amplitude `(a - z) ^ α + (z + a) ^ α` satisfies the
  hypotheses for `0 < α < 2`.

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive, J. C. Polkinghorne, *The Analytic S-Matrix*, Cambridge
  University Press (1966), ch. 1.
* H. M. Nussenzveig, *Causality and Dispersion Relations*, Academic Press (1972), ch. 1.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Amplitude

open Bornology Complex ComplexConjugate Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

variable {a : ℝ} {F G : ℂ → ℂ} {A B : ℝ → ℂ} {w : ℂ}

/-- The hypotheses of the subtracted dispersion relation for a crossing-even amplitude with the
threshold `a`. The function `F` is holomorphic outside the cuts `(-∞, -a]` and `[a, ∞)`, with the
boundary value `A` on the right-hand cut from above, including the branch point. It is even, real
between the cuts and `o(z²)` at infinity in the upper half-plane, and `Im A(x) / x³` is integrable
on the cut. For a scattering amplitude these are assumptions. -/
structure IsEvenDispersive (a : ℝ) (F : ℂ → ℂ) (A : ℝ → ℂ) : Prop
    extends IsCutPlaneContinuation (-a) a F A where
  /-- The amplitude is even under crossing, `F (-z) = F z`. -/
  crossing : IsCrossingRelated 0 (-a) a F F
  /-- The amplitude is real between the cuts. -/
  im_eq_zero : ∀ x ∈ Ioo (-a) a, (F x).im = 0
  /-- The amplitude has a finite limit at the branch point. This excludes a pole there. -/
  tendsto_branchPoint : Tendsto F (𝓝[upperHalfPlaneSet] (a : ℂ)) (𝓝 (A a))
  /-- The amplitude grows more slowly than `z²` in the upper half-plane. -/
  tendsto_div_sq : Tendsto (fun z ↦ F z / z ^ 2) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)
  /-- The dispersion integral converges after the subtraction. -/
  integrableOn : IntegrableOn (fun x ↦ (A x).im / x ^ 3) (Ioi a)

private theorem zero_mem_cutPlane_neg (ha : 0 < a) : (0 : ℂ) ∈ cutPlane (-a) a :=
  zero_mem_cutPlane.mpr ⟨neg_lt_zero.mpr ha, ha⟩

private theorem sq_sub_sq_ne_zero {x : ℝ} (hwx : ‖w‖ < x) : (x ^ 2 - w ^ 2 : ℂ) ≠ 0 := fun h ↦ by
  have hnorm := congrArg norm (sub_eq_zero.mp h)
  rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg ((norm_nonneg w).trans hwx.le)] at hnorm
  exact (pow_lt_pow_left₀ hwx (norm_nonneg w) two_ne_zero).ne' hnorm

private theorem tendsto_const_div_sq (c : ℂ) :
    Tendsto (fun z : ℂ ↦ c / z ^ 2) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (((tendsto_inv₀_cobounded (α := ℂ)).pow 2).const_mul c).mono_left inf_le_left

/-- A real constant satisfies the hypotheses, with vanishing absorptive part. -/
theorem isEvenDispersive_const (a c : ℝ) :
    IsEvenDispersive a (fun _ ↦ (c : ℂ)) (fun _ ↦ (c : ℂ)) where
  differentiableOn := differentiableOn_const _
  tendsto _ _ := tendsto_const_nhds
  crossing := isCrossingRelated_iff.mpr fun _ _ ↦ rfl
  im_eq_zero _ _ := ofReal_im c
  tendsto_branchPoint := tendsto_const_nhds
  tendsto_div_sq := tendsto_const_div_sq c
  integrableOn := by simp

namespace IsEvenDispersive

/-! ### Closure properties -/

/-- The continuation matters only on the cut plane, and the amplitude only on the closed right-hand
cut, including the branch point. -/
theorem congr (hF : IsEvenDispersive a F A) (hFG : EqOn G F (cutPlane (-a) a))
    (hAB : EqOn B A (Ici a)) : IsEvenDispersive a G B where
  toIsCutPlaneContinuation := hF.toIsCutPlaneContinuation.congr hFG (hAB.mono Ioi_subset_Ici_self)
  crossing := hF.crossing.congr hFG (by simpa using hFG)
  im_eq_zero x hx := by rw [hFG (ofReal_mem_cutPlane.mpr hx), hF.im_eq_zero x hx]
  tendsto_branchPoint := hAB self_mem_Ici ▸ hF.tendsto_branchPoint.congr'
    ((hFG.mono upperHalfPlaneSet_subset_cutPlane).symm.eventuallyEq_of_mem self_mem_nhdsWithin)
  tendsto_div_sq := hF.tendsto_div_sq.congr' (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [hFG (upperHalfPlaneSet_subset_cutPlane hz)])
  integrableOn := hF.integrableOn.congr_fun
    (fun x hx ↦ by simp only [hAB (Ioi_subset_Ici_self hx)]) measurableSet_Ioi

/-- The hypotheses are additive in the amplitude. -/
theorem add (hF : IsEvenDispersive a F A) (hG : IsEvenDispersive a G B) :
    IsEvenDispersive a (F + G) (A + B) where
  toIsCutPlaneContinuation := hF.toIsCutPlaneContinuation.add hG.toIsCutPlaneContinuation
  crossing := hF.crossing.add hG.crossing
  im_eq_zero x hx := by simp [hF.im_eq_zero x hx, hG.im_eq_zero x hx]
  tendsto_branchPoint := hF.tendsto_branchPoint.add hG.tendsto_branchPoint
  tendsto_div_sq := by simpa [add_div] using hF.tendsto_div_sq.add hG.tendsto_div_sq
  integrableOn := (hF.integrableOn.add hG.integrableOn).congr
    (ae_of_all _ fun x ↦ by simp [add_div])

/-- The hypotheses are preserved by a real factor. A complex one spoils the reality between the
cuts. -/
theorem const_smul (hF : IsEvenDispersive a F A) (c : ℝ) :
    IsEvenDispersive a ((c : ℂ) • F) ((c : ℂ) • A) where
  toIsCutPlaneContinuation := hF.toIsCutPlaneContinuation.const_smul c
  crossing := hF.crossing.const_smul c
  im_eq_zero x hx := by simp [hF.im_eq_zero x hx]
  tendsto_branchPoint := hF.tendsto_branchPoint.const_smul (c : ℂ)
  tendsto_div_sq := by simpa [mul_div_assoc] using hF.tendsto_div_sq.const_mul (c : ℂ)
  integrableOn := (hF.integrableOn.const_mul c).congr
    (ae_of_all _ fun x ↦ by simp [mul_div_assoc])

/-- A real constant can be added to the amplitude without changing its absorptive part. -/
theorem add_const (hF : IsEvenDispersive a F A) (c : ℝ) :
    IsEvenDispersive a (fun z ↦ F z + c) (fun x ↦ A x + c) :=
  hF.add (isEvenDispersive_const a c)

variable (h : IsEvenDispersive a F A)
include h

/-- An amplitude even under crossing takes equal values at `z` and `-z`. -/
theorem apply_neg {z : ℂ} (hz : z ∈ cutPlane (-a) a) : F (-z) = F z := by
  simpa using isCrossingRelated_iff.mp h.crossing z hz

/-! ### The dispersion relation -/

/-- The boundary values of the continuation on the whole real line. On the left-hand cut they are
given by crossing, and between the cuts they are the values of the continuation. -/
private theorem exists_tendsto (ha : 0 < a) (x : ℝ) :
    ∃ b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 b) ∧ (a < x → b = A x) ∧
      (x < -a → b = conj (A (-x))) ∧ (x ∈ Ioo (-a) a → b.im = 0) := by
  have hright : ∀ y : ℝ, a ≤ y → Tendsto F (𝓝[upperHalfPlaneSet] (y : ℂ)) (𝓝 (A y)) :=
    fun y hy ↦ hy.eq_or_lt.elim (fun e ↦ e ▸ h.tendsto_branchPoint) (h.tendsto y)
  rcases le_or_gt a x with hx | hx
  · exact ⟨A x, hright x hx, fun _ ↦ rfl, fun hx' ↦ by linarith, fun hx' ↦ absurd hx'.2 hx.not_gt⟩
  rcases le_or_gt x (-a) with hx' | hx'
  · have hcont : IsCutPlaneContinuation (0 - a) (0 - -a) F A := by
      simpa using h.toIsCutPlaneContinuation
    refine ⟨conj (A (-x)), hcont.tendsto_conj_of_tendsto_crossed h.crossing (by linarith)
      (by simpa using h.im_eq_zero) ?_, fun hx' ↦ by linarith, fun _ ↦ rfl,
      fun hx'' ↦ absurd hx''.1 hx'.not_gt⟩
    simpa using hright (-x) (by linarith)
  · have hmem : (x : ℂ) ∈ cutPlane (-a) a := ofReal_mem_cutPlane.mpr ⟨hx', hx⟩
    exact ⟨F x, tendsto_of_continuousOn_cutPlane h.differentiableOn.continuousOn hmem,
      fun hx' ↦ by linarith, fun hx'' ↦ by linarith, fun hx'' ↦ h.im_eq_zero x hx''⟩

/-- The Taylor coefficients of odd order at the origin vanish, because the amplitude is even. -/
theorem iteratedDeriv_apply_zero_of_odd (ha : 0 < a) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n F 0 = 0 := by
  have hev : (fun z ↦ F (-z)) =ᶠ[𝓝 0] F := ((isOpen_cutPlane _ _).eventually_mem
    (zero_mem_cutPlane_neg ha)).mono fun z hz ↦ h.apply_neg hz
  have hd := hev.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg, neg_zero, hn.neg_one_pow, neg_one_smul] at hd
  exact self_eq_neg.mp hd.symm

/-- The amplitude `(F z - F 0) / z²` has a holomorphic extension to the origin, because `F` is
even. -/
private theorem dslope_dslope_apply (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    dslope (dslope F 0) 0 z = (F z - F 0) / z ^ 2 := by
  rw [dslope_of_ne _ hz, slope_def_field, dslope_of_ne _ hz, slope_def_field, dslope_same,
    ← iteratedDeriv_one, h.iteratedDeriv_apply_zero_of_odd ha odd_one]
  field_simp
  ring

private theorem differentiableOn_dslope_dslope (ha : 0 < a) :
    DifferentiableOn ℂ (dslope (dslope F 0) 0) (cutPlane (-a) a) :=
  have hnhds := (isOpen_cutPlane (-a) a).mem_nhds (zero_mem_cutPlane_neg ha)
  (Complex.differentiableOn_dslope hnhds).mpr
    ((Complex.differentiableOn_dslope hnhds).mpr h.differentiableOn)

/-- The boundary values of `(F z - F 0) / z²` on the real line, and their imaginary parts. -/
private theorem exists_tendsto_dslope_dslope (ha : 0 < a) (x : ℝ) :
    ∃ c, Tendsto (dslope (dslope F 0) 0) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 c) ∧
      (x ≠ 0 → (a < x → c.im = (A x).im / x ^ 2) ∧ (x < -a → c.im = -(A (-x)).im / x ^ 2) ∧
        (x ∈ Ioo (-a) a → c.im = 0)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨dslope (dslope F 0) 0 0, ?_, fun h ↦ absurd rfl h⟩
    rw [ofReal_zero]
    exact tendsto_of_continuousOn_cutPlane (h.differentiableOn_dslope_dslope ha).continuousOn
      (zero_mem_cutPlane_neg ha)
  · obtain ⟨b, hb, hb₁, hb₂, hb₃⟩ := h.exists_tendsto ha x
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    have hF0 : (F 0).im = 0 := by simpa using h.im_eq_zero 0 ⟨neg_lt_zero.mpr ha, ha⟩
    have him : ((b - F 0) / x ^ 2).im = b.im / x ^ 2 := by
      rw [← ofReal_pow, div_ofReal_im, sub_im, hF0, sub_zero]
    refine ⟨(b - F 0) / x ^ 2, ?_, fun _ ↦ ⟨fun hx ↦ by rw [him, hb₁ hx],
      fun hx ↦ by rw [him, hb₂ hx, conj_im], fun hx ↦ by rw [him, hb₃ hx, zero_div]⟩⟩
    refine ((hb.sub_const _).div (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_pow 2).tendsto _)) (pow_ne_zero 2 hx')).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hx')] with z hz
      using (h.dslope_dslope_apply ha hz).symm

private theorem tendsto_dslope_dslope (ha : 0 < a) :
    Tendsto (dslope (dslope F 0) 0) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
  have hsub := h.tendsto_div_sq.sub (tendsto_const_div_sq (F 0))
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  rw [h.dslope_dslope_apply ha (by rintro rfl; simp at hz), sub_div]

omit h in
/-- The two cuts combine: for the odd extension `C` of `Im A x / x²` from the right-hand cut, the
Cauchy integral over the line is an integral over the right-hand cut. -/
private theorem integrable_and_integral_eq (ha : 0 < a) (hw : 0 < w.im)
    (hA : IntegrableOn (fun x ↦ (A x).im / x ^ 3) (Ioi a)) {C : ℝ → ℝ}
    (hC : ∀ x ≠ 0, (a < x → C x = (A x).im / x ^ 2) ∧ (x < -a → C x = -(A (-x)).im / x ^ 2) ∧
      (x ∈ Ioo (-a) a → C x = 0)) :
    Integrable (fun x : ℝ ↦ (C x : ℂ) / (x - w)) ∧ ∫ x : ℝ, (C x : ℂ) / (x - w) =
      2 * ∫ x in Ioi a, ((A x).im : ℂ) / (x * (x ^ 2 - w ^ 2)) := by
  have hsub := ofReal_sub_ne_zero_of_im_ne_zero hw.ne'
  have hadd : ∀ x : ℝ, (x + w : ℂ) ≠ 0 := fun x ↦ by
    simpa using ofReal_sub_ne_zero_of_im_ne_zero (z := -w) (by simpa using hw.ne') x
  -- `φ u` is the contribution of the right-hand cut to the Cauchy integral at `u`
  let φ : ℂ → ℝ → ℂ := fun u ↦
    (Ioi a).indicator fun x : ℝ ↦ (x * ((A x).im / x ^ 3 : ℝ) : ℂ) / (x - u)
  have hφ : ∀ u x, φ u x = if a < x then (x * ((A x).im / x ^ 3 : ℝ) : ℂ) / (x - u) else 0 :=
    fun u x ↦ indicator_apply _ _ _
  have hφint : ∀ {u : ℂ}, u.im ≠ 0 → Integrable (φ u) := fun hu ↦
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrable_ofReal_mul_div_sub hA.ofReal hu)
  have h₁ := hφint hw.ne'
  have h₂ := hφint (u := -w) (by simpa using hw.ne')
  have hae : (fun x ↦ φ w x + φ (-w) (-x)) =ᵐ[volume] fun x : ℝ ↦ (C x : ℂ) / (x - w) := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume a, Measure.ae_ne volume (-a)]
      with x hx0 hxa hxa'
    obtain ⟨hC₁, hC₂, hC₃⟩ := hC x hx0
    have hx0' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0
    rw [hφ, hφ]
    rcases lt_or_gt_of_ne hxa' with hx' | hx'
    · have hsub' : (-x + w : ℂ) ≠ 0 := fun h ↦ hsub x (by linear_combination -h)
      have hsub'' := hsub x
      simp only [hC₂ hx', (by linarith : ¬ a < x), (by linarith : a < -x), ↓reduceIte]
      push_cast
      rw [zero_add, sub_neg_eq_add]
      field_simp
      ring
    · rcases lt_or_gt_of_ne hxa with hx | hx
      · simp [hC₃ ⟨hx', hx⟩, hx.not_gt, (by linarith : ¬ a < -x)]
      · simp only [hC₁ hx, hx, (by linarith : ¬ a < -x), ↓reduceIte]
        push_cast
        rw [add_zero]
        field_simp
  refine ⟨(h₁.add h₂.comp_neg).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add h₁ h₂.comp_neg, integral_neg_eq_self (φ (-w)),
    ← integral_add h₁ h₂, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : a < x
  · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans hx).ne'
    have hsub' := hsub x
    have hadd' := hadd x
    simp only [hφ, hx, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr hx), sq_sub_sq]
    push_cast
    rw [sub_neg_eq_add]
    field_simp
    ring
  · simp [hφ, hx]

/-- The dispersion relation in the upper half-plane. -/
private theorem eq_add_integral_of_im_pos (ha : 0 < a) (hw : 0 < w.im) :
    F w = F 0 + 2 / Real.pi * w ^ 2 *
      ∫ x in Ioi a, ((A x).im : ℂ) / (x * (x ^ 2 - w ^ 2)) := by
  choose C hC hCim using h.exists_tendsto_dslope_dslope ha
  obtain ⟨hint, hval⟩ :=
    integrable_and_integral_eq ha hw h.integrableOn (C := fun x ↦ (C x).im) hCim
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have key := eq_integral_im_div_sub
    ((h.differentiableOn_dslope_dslope ha).mono upperHalfPlaneSet_subset_cutPlane) hC
    (h.tendsto_dslope_dslope ha) hw hint
  rw [h.dslope_dslope_apply ha hw0, hval, div_eq_iff (pow_ne_zero 2 hw0)] at key
  linear_combination key

omit h in
/-- For `|w| ≤ r < a` the integrand of the dispersion relation is bounded uniformly in `w`. -/
private theorem norm_im_div_le {r x : ℝ} (hr : r < a) (hw : ‖w‖ ≤ r) (hx : a < x) :
    ‖((A x).im : ℂ) / (x * (x ^ 2 - w ^ 2))‖ ≤ a ^ 2 / (a ^ 2 - r ^ 2) * ‖(A x).im / x ^ 3‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw
  have hx0 : 0 < x := (hr0.trans_lt hr).trans hx
  have har : 0 < a ^ 2 - r ^ 2 := sub_pos.mpr (by gcongr)
  have hax : a ^ 2 ≤ x ^ 2 := by gcongr; exact (hr0.trans_lt hr).le
  have hxr : 0 < x ^ 2 - r ^ 2 := by linarith
  have hden : x ^ 2 - r ^ 2 ≤ ‖(x ^ 2 - w ^ 2 : ℂ)‖ := by
    have h₁ := norm_sub_norm_le (x ^ 2 : ℂ) (w ^ 2)
    rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hx0.le] at h₁
    have h₂ : ‖w‖ ^ 2 ≤ r ^ 2 := by gcongr
    linarith
  have hkey : x ^ 2 / (x ^ 2 - r ^ 2) ≤ a ^ 2 / (a ^ 2 - r ^ 2) := by
    rw [div_le_div_iff₀ hxr har]
    nlinarith [mul_le_mul_of_nonneg_left hax (sq_nonneg r)]
  calc ‖((A x).im : ℂ) / (x * (x ^ 2 - w ^ 2))‖
      = |(A x).im| / (x * ‖(x ^ 2 - w ^ 2 : ℂ)‖) := by
        rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hx0.le, Real.norm_eq_abs]
    _ ≤ |(A x).im| / (x * (x ^ 2 - r ^ 2)) := by gcongr
    _ = x ^ 2 / (x ^ 2 - r ^ 2) * ‖(A x).im / x ^ 3‖ := by
        rw [norm_div, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hx0.le]
        field_simp
    _ ≤ a ^ 2 / (a ^ 2 - r ^ 2) * ‖(A x).im / x ^ 3‖ := by gcongr

/-- The integral in the dispersion relation is continuous in the gap between the cuts. -/
private theorem continuousAt_integral (hw : ‖w‖ < a) :
    ContinuousAt (fun z : ℂ ↦ ∫ x in Ioi a, ((A x).im : ℂ) / (x * (x ^ 2 - z ^ 2))) w := by
  obtain ⟨r, hwr, hra⟩ := exists_between hw
  have ha : 0 < a := (norm_nonneg w).trans_lt hw
  have hball : ∀ᶠ z in 𝓝 w, ‖z‖ ≤ r :=
    (continuous_norm.tendsto w).eventually_le_const hwr
  have hne : ∀ z : ℂ, ‖z‖ ≤ r → ∀ x ∈ Ioi a, (x * (x ^ 2 - z ^ 2) : ℂ) ≠ 0 := by
    intro z hz x hx
    exact mul_ne_zero (ofReal_ne_zero.mpr (ha.trans hx).ne')
      (sq_sub_sq_ne_zero (hz.trans_lt (hra.trans hx)))
  refine continuousAt_of_dominated ?_ ?_
    (h.integrableOn.norm.const_mul (a ^ 2 / (a ^ 2 - r ^ 2))) ?_
  · filter_upwards [hball] with z hz
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuous_ofReal.comp_continuousOn
      (continuous_im.comp_continuousOn h.continuousOn_amplitude)).div (by fun_prop) (hne z hz)
  · filter_upwards [hball] with z hz
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun x hx ↦ norm_im_div_le hra hz hx)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)
    exact continuousAt_const.div (by fun_prop) (hne w hwr.le x hx)

/-- **The subtracted dispersion relation.** Outside the cuts, a crossing-even amplitude is
`F w = F 0 + (2/π) w² ∫ₐ^∞ Im A(x) / (x (x² - w²)) dx`: the absorptive part determines the amplitude
up to the constant `F 0`. -/
theorem eq_add_integral (ha : 0 < a) (hw : w ∈ cutPlane (-a) a) :
    F w = F 0 + 2 / Real.pi * w ^ 2 *
      ∫ x in Ioi a, ((A x).im : ℂ) / (x * (x ^ 2 - w ^ 2)) := by
  rcases lt_trichotomy w.im 0 with him | him | him
  · simpa [h.apply_neg hw] using h.eq_add_integral_of_im_pos ha (w := -w) (by simpa using him)
  · -- a real point of the gap is a limit of points of the upper half-plane
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext rfl (by simp [him])⟩
    have := Real.nhdsWithin_upperHalfPlaneSet_neBot x
    have hx : ‖(x : ℂ)‖ < a := by simpa [abs_lt] using ofReal_mem_cutPlane.mp hw
    have hleft := tendsto_of_continuousOn_cutPlane h.differentiableOn.continuousOn hw
    have hright : ContinuousAt (fun z : ℂ ↦ F 0 + 2 / Real.pi * z ^ 2 *
        ∫ x in Ioi a, ((A x).im : ℂ) / (x * (x ^ 2 - z ^ 2))) x :=
      continuousAt_const.add ((by fun_prop : ContinuousAt (fun z : ℂ ↦ 2 / Real.pi * z ^ 2) x).mul
        (h.continuousAt_integral hx))
    refine tendsto_nhds_unique (hleft.congr' ?_)
      (hright.tendsto.mono_left (nhdsWithin_le_nhds (s := upperHalfPlaneSet)))
    filter_upwards [self_mem_nhdsWithin] with z hz using h.eq_add_integral_of_im_pos ha hz
  · exact h.eq_add_integral_of_im_pos ha him

/-- **Uniqueness of the spectral representation.** Two crossing-even amplitudes with the same
threshold agree up to their constants if and only if their absorptive parts agree on the cut. -/
theorem forall_sub_apply_zero_eq_iff (h' : IsEvenDispersive a G B) (ha : 0 < a) :
    (∀ w ∈ cutPlane (-a) a, F w - F 0 = G w - G 0) ↔ ∀ x, a < x → (A x).im = (B x).im := by
  constructor
  · intro heq x hx
    -- the constants are real, so the difference of the amplitudes does not affect `Im`
    have him : (F 0 - G 0).im = 0 := by
      have h₁ := h.im_eq_zero 0 ⟨neg_lt_zero.mpr ha, ha⟩
      have h₂ := h'.im_eq_zero 0 ⟨neg_lt_zero.mpr ha, ha⟩
      rw [ofReal_zero] at h₁ h₂
      rw [sub_im, h₁, h₂, sub_zero]
    have hc : (((F 0 - G 0).re : ℝ) : ℂ) = F 0 - G 0 := Complex.ext rfl (by simp [him])
    have hA := h.toIsCutPlaneContinuation.eq_of_eqOn
      (h'.add_const (F 0 - G 0).re).toIsCutPlaneContinuation (fun z hz ↦ by
        rw [hc]
        linear_combination heq z (upperHalfPlaneSet_subset_cutPlane hz)) hx
    simpa using congrArg im hA
  · intro heq w hw
    rw [h.eq_add_integral ha hw, h'.eq_add_integral ha hw, add_sub_cancel_left,
      add_sub_cancel_left, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [heq x hx]]

/-! ### The expansion at the origin -/

/-- The absorptive part divided by `x ^ n` is integrable on the cut for `n ≥ 3`. -/
theorem integrableOn_im_div_pow (ha : 0 < a) {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun x ↦ (A x).im / x ^ n) (Ioi a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine IntegrableOn.congr_fun (f := fun x ↦ (x ^ m)⁻¹ * ((A x).im / x ^ 3)) ?_ (fun x _ ↦ by
    simp only [div_eq_mul_inv, pow_add, mul_inv]; ring) measurableSet_Ioi
  refine h.integrableOn.bdd_mul (c := (a ^ m)⁻¹) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x (hx : a < x) ↦ ?_)
  rw [norm_inv, norm_pow, Real.norm_of_nonneg (ha.trans hx).le]
  gcongr

omit h in
/-- The geometric series of the dispersion kernel: for `|w| < x`, `1 / (x (x² - w²))` is the sum of
`w^(2k) / x^(2k+3)`. -/
private theorem hasSum_div_pow_mul_pow {x : ℝ} (hwx : ‖w‖ < x) (b : ℂ) :
    HasSum (fun k : ℕ ↦ b / x ^ (2 * k + 3) * w ^ (2 * k)) (b / (x * (x ^ 2 - w ^ 2))) := by
  have hx0 : 0 < x := (norm_nonneg w).trans_lt hwx
  have hx : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hne := sq_sub_sq_ne_zero hwx
  have hratio : ‖(w / x : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_div, norm_real, Real.norm_of_nonneg hx0.le]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hx0).mpr hwx) two_ne_zero
  have hval : b / x ^ 3 * (1 - (w / x) ^ 2)⁻¹ = b / (x * (x ^ 2 - w ^ 2)) := by
    have hsub : (1 - (w / x) ^ 2 : ℂ) = (x ^ 2 - w ^ 2) / x ^ 2 := by field_simp
    rw [hsub]
    field_simp
  rw [← hval]
  refine ((hasSum_geometric_of_norm_lt_one hratio).mul_left (b / x ^ 3 : ℂ)).congr_fun fun k ↦ ?_
  rw [← pow_mul, div_pow]
  field_simp
  ring

private theorem integrableOn_im_div_pow_mul_pow (ha : 0 < a) (w : ℂ) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ ((A x).im / x ^ (2 * k + 3) : ℂ) * w ^ (2 * k)) (Ioi a) := by
  have := (h.integrableOn_im_div_pow ha (n := 2 * k + 3) (by lia)).ofReal (𝕜 := ℂ)
  exact (this.mul_const (w ^ (2 * k))).congr (ae_of_all _ fun x ↦ by simp)

/-- For `|w| < a` the terms of the expansion are dominated by a geometric series of ratio
`(|w| / a)²`, which allows the sum and the integral to be exchanged. -/
private theorem summable_integral_norm (hw : ‖w‖ < a) :
    Summable fun k : ℕ ↦ ∫ x in Ioi a, ‖((A x).im / x ^ (2 * k + 3) : ℂ) * w ^ (2 * k)‖ := by
  have ha : 0 < a := (norm_nonneg w).trans_lt hw
  have hq : (‖w‖ / a) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one ha).mpr hw) two_ne_zero
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hq).mul_left (∫ x in Ioi a, ‖(A x).im / x ^ 3‖))
  rw [← integral_mul_const]
  refine setIntegral_mono_on (h.integrableOn_im_div_pow_mul_pow ha w k).norm
    (h.integrableOn.norm.mul_const _) measurableSet_Ioi fun x (hx : a < x) ↦ ?_
  have hx0 : 0 < x := ha.trans hx
  calc ‖((A x).im / x ^ (2 * k + 3) : ℂ) * w ^ (2 * k)‖
      = ‖(A x).im / x ^ 3‖ * ((‖w‖ / x) ^ 2) ^ k := by
        simp only [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hx0.le]
        rw [← pow_mul, div_pow]
        field_simp
        ring
    _ ≤ ‖(A x).im / x ^ 3‖ * ((‖w‖ / a) ^ 2) ^ k := by gcongr

/-- **Expansion of the dispersion relation.** For `|w| < a`, `F w - F 0` is the sum of the even
powers `w^n`, `n = 2, 4, …`, with the coefficients `(2/π) ∫ₐ^∞ Im A(x) / x^(n+1) dx`. -/
theorem hasSum_sub_apply_zero (hw : ‖w‖ < a) :
    HasSum (fun k : ℕ ↦ ((2 / Real.pi * ∫ x in Ioi a, (A x).im / x ^ (2 * k + 3) : ℝ) : ℂ) *
      w ^ (2 * k + 2)) (F w - F 0) := by
  have ha : 0 < a := (norm_nonneg w).trans_lt hw
  -- exchange the sum over `k` with the integral over the cut
  have hsum := (hasSum_integral_of_summable_integral_norm
    (h.integrableOn_im_div_pow_mul_pow ha w) (h.summable_integral_norm hw)).mul_left
      (2 / Real.pi * w ^ 2)
  -- under the integral the geometric series gives the kernel of the dispersion relation
  rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : a < x) ↦
      (hasSum_div_pow_mul_pow (hw.trans hx) ((A x).im : ℂ)).tsum_eq,
    ← sub_eq_iff_eq_add'.mpr (h.eq_add_integral ha (mem_cutPlane_of_norm_lt hw))] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [integral_mul_const, ofReal_mul, ← integral_complex_ofReal]
  push_cast
  ring

/-- **Taylor coefficients at the origin.** For even `n ≥ 2` the coefficient `F⁽ⁿ⁾(0) / n!` is
`(2/π) ∫ₐ^∞ Im A(x) / x^(n+1) dx`. -/
theorem iteratedDeriv_apply_zero (ha : 0 < a) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    iteratedDeriv n F 0 =
      n.factorial * ((2 / Real.pi * ∫ x in Ioi a, (A x).im / x ^ (n + 1) : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun m ↦ if Even m then
    if m = 0 then F 0 else ((2 / Real.pi * ∫ x in Ioi a, (A x).im / x ^ (m + 1) : ℝ) : ℂ) else 0
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) a :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 ha)
  have hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasSum (fun m ↦ c m * z ^ m) (F z) := by
    filter_upwards [hball] with z hz
    have heven : HasSum (fun k ↦ c (2 * k) * z ^ (2 * k)) (F z) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [c, mul_add, Nat.even_add, add_assoc] using
        h.hasSum_sub_apply_zero (by simpa using hz)
    simpa using heven.even_add_odd (f := fun m ↦ c m * z ^ m) (m' := 0) (by simp [c])
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      HasSum (fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 * z ^ m) (F z) := by
    filter_upwards [hball] with z hz
    have hdiff : DifferentiableOn ℂ F (Metric.ball 0 a) := h.differentiableOn.mono fun y hy ↦
      mem_cutPlane_of_norm_lt (by simpa using hy)
    refine (hasSum_taylorSeries_on_ball hdiff hz).congr_fun fun m ↦ ?_
    simp only [sub_zero, smul_eq_mul]
    ring
  have key := congrFun (FormalMultilinearSeries.ofScalars_coeff_eq_of_hasSum_nhdsNE hd hc) n
  simp only [c, hn, hn0, ↓reduceIte] at key
  rw [← key, mul_inv_cancel_left₀ (mod_cast n.factorial_ne_zero)]

end IsEvenDispersive

/-! ### An amplitude with these properties -/

/-- **The two-cut power amplitude satisfies the hypotheses.** For `0 < α < 2` the amplitude
`(a - z) ^ α + (z + a) ^ α` is crossing-even, finite at the branch points and `o(z²)`. For `1 < α`
it is not `o(z)`. -/
theorem isEvenDispersive_twoCutPowerAmplitude {α : ℝ} (ha : 0 < a) (hα : α ∈ Ioo (0 : ℝ) 2) :
    IsEvenDispersive a (twoCutPowerAmplitude (-a) a α 1)
      fun x ↦ (x - a : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α)) + (x + a : ℂ) ^ (α : ℂ) where
  toIsCutPlaneContinuation := by
    simpa using isCutPlaneContinuation_twoCutPowerAmplitude (sL := -a) (sR := a) (α := α)
      (fun _ ↦ by simpa using hα.1) 1
  crossing := by
    simpa using isCrossingRelated_twoCutPowerAmplitude 0 (-a) a α (one_mul (1 : ℂ))
  im_eq_zero x hx := by simpa using im_twoCutPowerAmplitude_eq_zero α 1 hx
  tendsto_branchPoint := by
    have h₁ := tendsto_ofReal_sub_cpow (x := a) (c := a) (α := α) (Or.inr (by simpa using hα.1))
    have h₂ := tendsto_sub_ofReal_cpow (x := a) (c := -a) (α := α) (Or.inr (by simpa using hα.1))
    simpa [funext (twoCutPowerAmplitude_def (-a) a α 1)] using h₁.add h₂
  tendsto_div_sq := by
    have hlim : Tendsto (fun z : ℂ ↦ 2 * 2 ^ α * ‖z‖ ^ (-(2 - α))) (cobounded ℂ) (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)).comp
        tendsto_norm_cobounded_atTop).const_mul (2 * 2 ^ α)
    refine (squeeze_zero_norm' ?_ hlim).mono_left inf_le_left
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop a] with z hz
    have hz0 : 0 < ‖z‖ := ha.trans_le hz
    have hpow : ∀ u : ℂ, ‖u‖ ≤ 2 * ‖z‖ → ‖u ^ (α : ℂ)‖ ≤ 2 ^ α * ‖z‖ ^ α := fun u hu ↦ by
      rw [norm_cpow_real, ← Real.mul_rpow zero_le_two hz0.le]
      exact Real.rpow_le_rpow (norm_nonneg u) hu hα.1.le
    have hna : ‖(a : ℂ)‖ ≤ ‖z‖ := by rwa [norm_real, Real.norm_of_nonneg ha.le]
    have h₁ := hpow (a - z) ((norm_sub_le _ _).trans (by linarith))
    have h₂ := hpow (z + a) ((norm_add_le _ _).trans (by linarith))
    rw [twoCutPowerAmplitude_def, one_mul, ofReal_neg, sub_neg_eq_add, norm_div, norm_pow,
      div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hz0]
    norm_num
    linarith [norm_add_le ((a - z : ℂ) ^ (α : ℂ)) ((z + a : ℂ) ^ (α : ℂ))]
  integrableOn := by
    have hmaj : IntegrableOn (fun x : ℝ ↦ x ^ (α - 3)) (Ioi a) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [hα.2]) ha
    refine IntegrableOn.congr_fun (f := fun x ↦
      -Real.sin (Real.pi * α) * ((x - a) ^ α / x ^ 3)) (Integrable.const_mul ?_ _)
      (fun x (hx : a < x) ↦ ?_) measurableSet_Ioi
    · have hmeas : Measurable fun x : ℝ ↦ (x - a) ^ α / x ^ 3 := by fun_prop
      refine hmaj.mono' hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun x (hx : a < x) ↦ ?_))
      have hx0 : 0 < x := ha.trans hx
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.le
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub hx0,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      gcongr
      · exact hα.1.le
      · linarith
    · have him := im_sub_cpow_mul_exp_add_mul_sub_cpow (sL := -a) (α := α) (η := 1) hx.le
        (by linarith)
      rw [ofReal_one, one_mul, ofReal_neg, sub_neg_eq_add] at him
      simp only [him, mul_div_assoc]

end EpsilonEridani.QFT.Scattering.Amplitude
