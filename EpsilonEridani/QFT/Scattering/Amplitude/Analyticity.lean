/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.SlitPlaneExtensions
public import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.BoundaryValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Cpow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Analyticity and crossing of the elastic amplitude at fixed momentum transfer

The elastic amplitude `A(s, t)` of two spinless particles of masses `m₁` and `m₂` is taken as data,
a function `A : ℝ → ℝ → ℂ` of the squared centre-of-mass energy `s` and the momentum transfer
`t ≤ 0`. It is the Lorentz-invariant amplitude, defined by `S = 1 + i (2π)⁴ δ⁴(P_f - P_i) A` between
states normalised to `2E` particles per unit volume, for which the optical theorem at high energy
reads `Im A(s, 0) = s σ_tot`. Analyticity and crossing are preserved when the amplitude is
multiplied by any constant, and `IsCutPlaneContinuation.tendsto_integral_im_sub_upperBoxIntegral`
holds for every complex multiple, although `Im A` gives the total cross section only in this
normalisation. The statements that assume the continuation real between the cuts (`apply_conj`,
`tendsto_discontinuity`, `tendsto_conj_of_tendsto_crossed`, `tendsto_leftCut` and
`tendsto_crossed`) apply to real multiples only, not to `i A`. A normalisation that differs by a
factor depending on `s`, such as `A / (8π √s)`, has other analytic properties.

## The two hypotheses

Analytic S-matrix theory assumes two properties of the amplitude. They are **hypotheses, not
results**: they are not proved here, and appear as named propositions that theorems take as
arguments.

* *Fixed-`t` analyticity*, `IsFixedTAnalytic`. For each `t ≤ 0` the amplitude is the boundary value,
  from the upper half-plane, of a function `F t` holomorphic in the `s`-plane outside two cuts. The
  right-hand cut starts at the lowest threshold `s = s₀` of the direct channel, and the left-hand
  cut at the lowest threshold `u = u₀` of the crossed channel, where `s + t + u = 2 m₁² + 2 m₂²`.
  When `a b` and `a bbar` are the lightest states to which the channels couple, both thresholds are
  `(m₁ + m₂)²`. They are separate parameters because this fails for `p p` scattering: the crossed
  channel `p pbar` annihilates into pions, and `u₀` is a pion threshold far below `s₀ = 4 m_p²`. The
  hypothesis excludes poles from bound states or single-particle exchange; an amplitude with such
  poles can satisfy it after they are subtracted. The energies between the threshold `s₀` and the
  physical region, which for `t < 0` begins above `(m₁ + m₂)²`, are not physical. The amplitude
  there is understood as its continuation in `s`, and `IsFixedTAnalytic.eqOn_upperHalfPlaneSet`
  shows that any interval of physical energies determines it.
* *Crossing*, `IsCrossingRelated`. The continuation `F` of the amplitude for `a b → a b` and the
  continuation `Fbar` of the amplitude for `a bbar → a bbar` are the same function, with `s` and `u`
  exchanged. The relation has content only when the cuts do not meet. It ties the values of `Fbar`
  in the upper half-plane to those of `F` in the lower one, and only the gap between the cuts
  connects these to the boundary value of `F` from above. When the cuts touch or overlap, a
  continuation may be replaced by any other holomorphic function in the lower half-plane, and any
  two amplitudes with continuations have continuations related by crossing.

The definitions refer to a pair of branch points `sL` and `sR`, for the slice of the amplitude at
one value of `t`, and to the sum `σ = s + u`, which is `crossingSum m₁ m₂ t` for the elastic
amplitude. The point crossed from `s` is `σ - s`, and the crossed-channel amplitude has the branch
points `σ - sR` and `σ - sL`. These are again `sL` and `sR` when `σ = sL + sR`, that is, when both
channels have the same threshold.

## Main definitions

* `cutPlane sL sR`: the complex plane without the cuts `(-∞, sL]` and `[sR, ∞)`.
* `IsCutPlaneContinuation sL sR F A`: `F` is holomorphic on the cut plane with boundary value `A`
  on the right-hand cut.
* `IsCrossingRelated σ sL sR F Fbar`: `Fbar (σ - s) = F s` on the cut plane of `F`. It constrains
  the amplitudes only for `sL < sR`.
* `crossingSum m₁ m₂ t`: the value `2 m₁² + 2 m₂² - t` of `s + u`.
* `IsFixedTAnalytic m₁ m₂ s₀ u₀ F A`: the analyticity hypothesis for every `t ≤ 0`, with thresholds
  `s₀` and `u₀` of the direct and the crossed channel.
* `twoCutPowerAmplitude sL sR α η`: the amplitude `(sR - s) ^ α + η (s - sL) ^ α`.

## Main results

* `IsCutPlaneContinuation.eqOn_cutPlane`: when the cuts do not meet, two amplitudes that agree at
  the energies near one point of the right-hand cut have the same continuation.
  `IsCutPlaneContinuation.eqOn_upperHalfPlaneSet` is the version on the upper half-plane, valid also
  when the cuts meet.
* `IsCutPlaneContinuation.tendsto_integral_im_sub_upperBoxIntegral`: on a segment of the right-hand
  cut the imaginary part of the amplitude determines the real part, up to the integral of the
  continuation over the other sides of a box standing on the segment.
* `IsCutPlaneContinuation.apply_conj`: a continuation real between the cuts is hermitian analytic,
  `F (conj s) = conj (F s)`. Its discontinuity across the right-hand cut is then `2 i Im A`
  (`IsCutPlaneContinuation.tendsto_discontinuity`).
* `IsCutPlaneContinuation.tendsto_conj_of_tendsto_crossed`: when the cuts do not meet and the
  crossed-channel continuation is real between them, crossing turns a boundary value of that
  continuation at `σ - s` into the conjugate boundary value at `s`.
* `IsCutPlaneContinuation.tendsto_leftCut`: when the cuts do not meet and the crossed-channel
  continuation is real between them, crossing makes the boundary value on the left-hand cut from
  above the conjugate of the crossed-channel amplitude. `IsFixedTAnalytic.tendsto_crossed`
  states this for the elastic amplitude in terms of `s`, `t` and `u`.
* `IsCrossingRelated.forall_eq_mul_iff`: when both channels have the same threshold and the cuts do
  not meet, the crossed-channel amplitude is `η` times the direct one exactly when `F` goes into
  `η F` under crossing. Signature is this property with `η = ±1`. `IsCrossingRelated.add_crossed`
  and `IsCrossingRelated.sub_crossed` split an amplitude into a part even and a part odd under
  crossing.
* `isFixedTAnalytic_twoCutPowerAmplitude` and `isCrossingRelated_twoCutPowerAmplitude`: the
  two-cut power amplitude satisfies both hypotheses, for `η = ±1` and an exponent `α t` that may
  depend on `t` and has positive real part at those `t` for which the cuts overlap. Its boundary
  value is `(s - sR) ^ α e^{-iπα} + η (s - sL) ^ α`. When the two branch points coincide this is a
  power of the energy times `η + e^{-iπα}`, the signature factor of Regge theory.

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive, J. C. Polkinghorne, *The Analytic S-Matrix*, Cambridge
  University Press (1966), ch. 1–2.
* V. Barone, E. Predazzi, *High-Energy Particle Diffraction*, Springer (2002), ch. 3–5.
* V. N. Gribov, *The Theory of Complex Angular Momenta*, Cambridge University Press (2003), ch. 1.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Amplitude

open Complex ComplexConjugate Filter Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {σ sL sR : ℝ} {F G Fbar Gbar : ℂ → ℂ} {A B Abar : ℝ → ℂ} {s : ℂ}

/-! ### The cut plane -/

/-- The complex plane without the cuts `(-∞, sL]` and `[sR, ∞)` on the real line. -/
def cutPlane (sL sR : ℝ) : Set ℂ := {s | s.im ≠ 0 ∨ s.re ∈ Ioo sL sR}

theorem mem_cutPlane : s ∈ cutPlane sL sR ↔ s.im ≠ 0 ∨ s.re ∈ Ioo sL sR := Iff.rfl

/-- The real points of the cut plane are those strictly between the branch points. -/
@[simp]
theorem ofReal_mem_cutPlane {x : ℝ} : (x : ℂ) ∈ cutPlane sL sR ↔ x ∈ Ioo sL sR := by
  simp [mem_cutPlane]

theorem upperHalfPlaneSet_subset_cutPlane : upperHalfPlaneSet ⊆ cutPlane sL sR :=
  fun _ hs ↦ Or.inl (ne_of_gt hs)

/-- The plane with both cuts is contained in the plane with the right-hand cut only. -/
theorem cutPlane_subset_rightCutPlane (sL sR : ℝ) : cutPlane sL sR ⊆ rightCutPlane sR :=
  fun _ hs ↦ mem_rightCutPlane.mpr ((mem_cutPlane.mp hs).imp_right And.right)

theorem isOpen_cutPlane (sL sR : ℝ) : IsOpen (cutPlane sL sR) :=
  TauCeti.isOpen_setOf_im_ne_zero_or_re_mem isOpen_Ioo

/-- When the cuts do not meet, the cut plane is connected: the upper and the lower half-plane
communicate through the gap between the branch points. -/
theorem isPreconnected_cutPlane (h : sL < sR) : IsPreconnected (cutPlane sL sR) := by
  obtain ⟨c, hc⟩ := nonempty_Ioo.mpr h
  exact (((convex_Ioo sL sR).starConvex_setOf_im_ne_zero_or_re_mem hc).isPathConnected
    (ofReal_mem_cutPlane.mpr hc)).isConnected.isPreconnected

@[simp]
theorem conj_mem_cutPlane : conj s ∈ cutPlane sL sR ↔ s ∈ cutPlane sL sR := by
  simp [mem_cutPlane]

/-- Crossing `s ↦ σ - s` takes the plane cut from `sL` and `sR` to the plane cut from `σ - sR` and
`σ - sL`: it exchanges the two cuts. -/
@[simp]
theorem sub_mem_cutPlane :
    (σ - s : ℂ) ∈ cutPlane (σ - sR) (σ - sL) ↔ s ∈ cutPlane sL sR := by
  simp only [mem_cutPlane, sub_im, ofReal_im, zero_sub, neg_ne_zero, sub_re, ofReal_re, mem_Ioo,
    sub_lt_sub_iff_left, and_comm]

/-- Crossing about the midpoint of the branch points maps the cut plane to itself. -/
theorem add_sub_mem_cutPlane :
    ((sL + sR : ℝ) - s : ℂ) ∈ cutPlane sL sR ↔ s ∈ cutPlane sL sR := by
  simpa only [add_sub_cancel_left, add_sub_cancel_right] using
    sub_mem_cutPlane (σ := sL + sR) (sL := sL) (sR := sR) (s := s)

/-- A plane cut symmetrically about the origin is mapped to itself by `s ↦ -s`. -/
@[simp]
theorem neg_mem_cutPlane {a : ℝ} : -s ∈ cutPlane (-a) a ↔ s ∈ cutPlane (-a) a := by
  simpa using add_sub_mem_cutPlane (sL := -a) (sR := a) (s := s)

/-- The origin lies in the cut plane when it lies strictly between the branch points. -/
@[simp]
theorem zero_mem_cutPlane : (0 : ℂ) ∈ cutPlane sL sR ↔ sL < 0 ∧ 0 < sR := by
  simp [mem_cutPlane]

/-- The disc of radius `a` about the origin does not meet the cuts that start at `±a`. -/
theorem mem_cutPlane_of_norm_lt {a : ℝ} (hs : ‖s‖ < a) : s ∈ cutPlane (-a) a :=
  mem_cutPlane.mpr (Or.inr (abs_lt.mp ((abs_re_le_norm s).trans_lt hs)))

/-- A function continuous on the cut plane tends to its own value at each point of the cut plane
from the upper half-plane. At the real points between the cuts this is its boundary value. -/
theorem tendsto_of_continuousOn_cutPlane (hF : ContinuousOn F (cutPlane sL sR))
    (hs : s ∈ cutPlane sL sR) : Tendsto F (𝓝[upperHalfPlaneSet] s) (𝓝 (F s)) :=
  (hF.continuousAt ((isOpen_cutPlane sL sR).mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds

/-- On the cut plane `sR - s` avoids the cut of the principal logarithm. -/
theorem ofReal_sub_mem_slitPlane (hs : s ∈ cutPlane sL sR) : (sR - s : ℂ) ∈ slitPlane :=
  ofReal_sub_mem_slitPlane_iff.mpr (cutPlane_subset_rightCutPlane sL sR hs)

/-- On the cut plane `s - sL` avoids the cut of the principal logarithm. -/
theorem sub_ofReal_mem_slitPlane (hs : s ∈ cutPlane sL sR) : (s - sL : ℂ) ∈ slitPlane := by
  rcases hs with hs | hs
  · exact Or.inr (by simpa using hs)
  · exact Or.inl (by simpa using hs.1)

/-- On the plane cut symmetrically from `±a`, `a² - s²` avoids the cut of the principal square
root. -/
theorem sq_sub_sq_mem_slitPlane {a : ℝ} (ha : 0 < a) (hs : s ∈ cutPlane (-a) a) :
    (a ^ 2 - s ^ 2 : ℂ) ∈ slitPlane := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hsub := TauCeti.div_ofReal_mem_slitPlane (ofReal_sub_mem_slitPlane hs) ha
  have hadd := TauCeti.div_ofReal_mem_slitPlane (sub_ofReal_mem_slitPlane hs) ha
  rw [sub_div, div_self ha0] at hsub
  rw [ofReal_neg, sub_neg_eq_add, add_div, div_self ha0, add_comm] at hadd
  have key := TauCeti.ofReal_mul_mem_slitPlane (pow_pos ha 2)
    (one_sub_sq_mem_slitPlane_iff.mpr ⟨hsub, hadd⟩)
  rwa [show ((a ^ 2 : ℝ) : ℂ) * (1 - (s / a) ^ 2) = a ^ 2 - s ^ 2 by
    push_cast; field_simp] at key

/-- On the plane cut symmetrically from `±a`, the denominator `1 - x² s²` of a dispersion integral
does not vanish when `|x| a ≤ 1`: its zeros `s = ±1 / x` lie on the cuts. -/
theorem one_sub_sq_mul_sq_ne_zero {a x : ℝ} (hx : |x| * a ≤ 1) (hs : s ∈ cutPlane (-a) a) :
    (1 - x ^ 2 * s ^ 2 : ℂ) ≠ 0 := fun h ↦ by
  have key : ∀ w ∈ cutPlane (-a) a, (x * w : ℂ) ≠ 1 := fun w hw h1 ↦ by
    have hx0 : x ≠ 0 := by rintro rfl; simp at h1
    rw [eq_inv_of_mul_eq_one_right h1, ← ofReal_inv, ofReal_mem_cutPlane] at hw
    have := mul_lt_mul_of_pos_left (abs_lt.mpr hw) (abs_pos.mpr hx0)
    rw [← abs_mul, mul_inv_cancel₀ hx0, abs_one] at this
    exact this.not_ge hx
  have hsq : (x * s : ℂ) ^ 2 = 1 := by linear_combination -h
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact key s hs h1
  · exact key (-s) (neg_mem_cutPlane.mpr hs) (by linear_combination -h1)

/-! ### Continuation from the right-hand cut -/

/-- `F` is an analytic continuation of the amplitude `A` to the plane cut along `(-∞, sL]` and
`[sR, ∞)`: it is holomorphic on the cut plane, and tends to `A s` at every point `s > sR` of the
right-hand cut from the upper half-plane. That an amplitude has such a continuation at fixed
momentum transfer is an assumption of analytic S-matrix theory. -/
structure IsCutPlaneContinuation (sL sR : ℝ) (F : ℂ → ℂ) (A : ℝ → ℂ) : Prop where
  /-- The continuation is holomorphic outside the cuts. -/
  differentiableOn : DifferentiableOn ℂ F (cutPlane sL sR)
  /-- The amplitude is the boundary value from above on the right-hand cut. -/
  tendsto : ∀ s : ℝ, sR < s → Tendsto F (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 (A s))

namespace IsCutPlaneContinuation

/-- The continuation matters only on the cut plane, and the amplitude only above the branch point
`sR`. -/
theorem congr (hF : IsCutPlaneContinuation sL sR F A) (hFG : EqOn G F (cutPlane sL sR))
    (hAB : EqOn B A (Ioi sR)) : IsCutPlaneContinuation sL sR G B :=
  ⟨hF.differentiableOn.congr hFG, fun s hs ↦ hAB hs ▸ (hF.tendsto s hs).congr'
    ((hFG.mono upperHalfPlaneSet_subset_cutPlane).symm.eventuallyEq_of_mem self_mem_nhdsWithin)⟩

theorem add (hF : IsCutPlaneContinuation sL sR F A) (hG : IsCutPlaneContinuation sL sR G B) :
    IsCutPlaneContinuation sL sR (F + G) (A + B) :=
  ⟨hF.differentiableOn.add hG.differentiableOn, fun s hs ↦ (hF.tendsto s hs).add (hG.tendsto s hs)⟩

theorem sub (hF : IsCutPlaneContinuation sL sR F A) (hG : IsCutPlaneContinuation sL sR G B) :
    IsCutPlaneContinuation sL sR (F - G) (A - B) :=
  ⟨hF.differentiableOn.sub hG.differentiableOn, fun s hs ↦ (hF.tendsto s hs).sub (hG.tendsto s hs)⟩

/-- A change of the normalisation of the amplitude by a constant does not affect analyticity. -/
theorem const_smul (hF : IsCutPlaneContinuation sL sR F A) (c : ℂ) :
    IsCutPlaneContinuation sL sR (c • F) (c • A) :=
  ⟨hF.differentiableOn.const_smul c, fun s hs ↦ (hF.tendsto s hs).const_smul c⟩

theorem differentiableOn_upperHalfPlaneSet (hF : IsCutPlaneContinuation sL sR F A) :
    DifferentiableOn ℂ F upperHalfPlaneSet :=
  hF.differentiableOn.mono upperHalfPlaneSet_subset_cutPlane

/-- The amplitude is continuous on the right-hand cut. -/
theorem continuousOn_amplitude (hF : IsCutPlaneContinuation sL sR F A) : ContinuousOn A (Ioi sR) :=
  continuousOn_of_tendsto_upperHalfPlaneSet hF.differentiableOn_upperHalfPlaneSet.continuousOn
    hF.tendsto

/-- **The amplitude determines its continuation.** Two amplitudes that agree at the energies near
one point of the right-hand cut have the same continuation to the upper half-plane. -/
theorem eqOn_upperHalfPlaneSet (hF : IsCutPlaneContinuation sL sR F A)
    (hG : IsCutPlaneContinuation sL sR G B) {s₀ : ℝ} (hs₀ : sR < s₀) (hAB : A =ᶠ[𝓝 s₀] B) :
    EqOn F G upperHalfPlaneSet := by
  refine eqOn_upperHalfPlaneSet_of_tendsto_sub hF.differentiableOn_upperHalfPlaneSet
    hG.differentiableOn_upperHalfPlaneSet (x₀ := s₀) ?_
  filter_upwards [hAB, lt_mem_nhds hs₀] with x hx hsx
  rw [← sub_eq_zero.mpr hx]
  exact (hF.tendsto x hsx).sub (hG.tendsto x hsx)

/-- When the cuts do not meet, two amplitudes that agree at the energies near one point of the
right-hand cut have the same continuation to the whole cut plane, including the lower half-plane. -/
theorem eqOn_cutPlane (hF : IsCutPlaneContinuation sL sR F A)
    (hG : IsCutPlaneContinuation sL sR G B) (h : sL < sR) {s₀ : ℝ} (hs₀ : sR < s₀)
    (hAB : A =ᶠ[𝓝 s₀] B) : EqOn F G (cutPlane sL sR) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hF.differentiableOn.analyticOnNhd (isOpen_cutPlane sL sR))
    (hG.differentiableOn.analyticOnNhd (isOpen_cutPlane sL sR)) (isPreconnected_cutPlane h)
    (upperHalfPlaneSet_subset_cutPlane hI)
    ((hF.eqOn_upperHalfPlaneSet hG hs₀ hAB).eventuallyEq_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds hI))

/-- The continuation determines the amplitude on the right-hand cut. -/
theorem eq_of_eqOn (hF : IsCutPlaneContinuation sL sR F A) (hG : IsCutPlaneContinuation sL sR G B)
    (hFG : EqOn F G upperHalfPlaneSet) {x : ℝ} (hx : sR < x) : A x = B x :=
  haveI := Real.nhdsWithin_upperHalfPlaneSet_neBot x
  tendsto_nhds_unique ((hF.tendsto x hx).congr' (hFG.eventuallyEq_of_mem self_mem_nhdsWithin))
    (hG.tendsto x hx)

/-- **The real part of the amplitude from its imaginary part.** For a segment `[a, b]` of the
right-hand cut, the amplitude at an interior point is the limit, from the upper half-plane, of the
Cauchy integral `π⁻¹ ∫ Im A y / (y - w) dy` of the *imaginary part* of the amplitude over `[a, b]`,
minus `(2πi)⁻¹` times the difference of `upperBoxIntegral F a b h w` and the conjugate of
`upperBoxIntegral F a b h (conj w)`. These are integrals of the continuation over the three other
sides of the box `[a, b] × [0, h]`. The real part of this statement is a dispersion relation on a
finite contour. -/
theorem tendsto_integral_im_sub_upperBoxIntegral (hF : IsCutPlaneContinuation sL sR F A)
    {a b h x : ℝ} (ha : sR < a) (hx : x ∈ Ioo a b) (hh : 0 < h) :
    Tendsto (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * (∫ y in a..b, ((A y).im : ℂ) / (y - w)) -
      (2 * Real.pi * I)⁻¹ *
        (upperBoxIntegral F a b h w - conj (upperBoxIntegral F a b h (conj w))))
      (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)) := by
  refine (hF.tendsto x (ha.trans hx.1)).congr' ?_
  have hnhds : re ⁻¹' Ioo a b ∩ im ⁻¹' Iio h ∈ 𝓝 (x : ℂ) :=
    ((isOpen_Ioo.preimage continuous_re).inter (isOpen_Iio.preimage continuous_im)).mem_nhds
      ⟨by simpa using hx, by simpa using hh⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with w hw hwx
  exact eq_integral_im_div_sub_sub_upperBoxIntegral hF.differentiableOn_upperHalfPlaneSet
    (fun y hy ↦ hF.tendsto y (ha.trans_le hy.1)) hwx.1 ⟨hw, hwx.2⟩

/-- **Hermitian analyticity.** When the cuts do not meet and the continuation is real between them,
it takes conjugate values at conjugate points. -/
theorem apply_conj (hF : IsCutPlaneContinuation sL sR F A) (h : sL < sR)
    (hreal : ∀ x ∈ Ioo sL sR, (F x).im = 0) (hs : s ∈ cutPlane sL sR) :
    F (conj s) = conj (F s) := by
  obtain ⟨c, hc⟩ := nonempty_Ioo.mpr h
  refine TauCeti.apply_conj_eq_conj_of_real_on_axis (isOpen_cutPlane sL sR)
    (isPreconnected_cutPlane h) (fun z hz ↦ conj_mem_cutPlane.mpr hz) (ofReal_mem_cutPlane.mpr hc)
    hF.differentiableOn (fun z hz him ↦ ?_) hs
  have hz' : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
  rw [← hz'] at hz ⊢
  exact hreal _ (ofReal_mem_cutPlane.mp hz)

/-- The discontinuity across the right-hand cut of a continuation that is real between the cuts is
`2 i` times the imaginary part of the amplitude. -/
theorem tendsto_discontinuity (hF : IsCutPlaneContinuation sL sR F A) (h : sL < sR)
    (hreal : ∀ x ∈ Ioo sL sR, (F x).im = 0) {x : ℝ} (hx : sR < x) :
    Tendsto (fun z ↦ F z - F (conj z)) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (2 * I * (A x).im)) := by
  refine tendsto_sub_apply_conj (hF.tendsto x hx) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hF.apply_conj h hreal (upperHalfPlaneSet_subset_cutPlane hz)

end IsCutPlaneContinuation

/-! ### Crossing -/

/-- The crossing relation at fixed momentum transfer, where the energies of the two channels add up
to `s + u = σ`: the continuation `Fbar` of the crossed-channel amplitude, at the energy `σ - s`
crossed from `s`, equals the continuation `F` of the direct one at `s`. The plane of `F` is cut from
`sL` and `sR`, and that of `Fbar` from `σ - sR` and `σ - sL`. This is an assumption of analytic
S-matrix theory.

The relation constrains the amplitudes only for `sL < sR`, when the cuts do not meet. For `sR ≤ sL`
the values of a continuation in the lower half-plane are independent of the amplitude, and any two
amplitudes that have continuations have continuations related in this way. -/
def IsCrossingRelated (σ sL sR : ℝ) (F Fbar : ℂ → ℂ) : Prop :=
  ∀ s ∈ cutPlane sL sR, Fbar (σ - s) = F s

theorem isCrossingRelated_iff :
    IsCrossingRelated σ sL sR F Fbar ↔ ∀ s ∈ cutPlane sL sR, Fbar (σ - s) = F s := Iff.rfl

namespace IsCrossingRelated

/-- Crossing twice returns to the direct channel. -/
theorem symm (h : IsCrossingRelated σ sL sR F Fbar) :
    IsCrossingRelated σ (σ - sR) (σ - sL) Fbar F := fun s hs ↦ by
  have hs' : (σ - s : ℂ) ∈ cutPlane sL sR := by
    rwa [← sub_mem_cutPlane (σ := σ), sub_sub_cancel]
  simpa using (h _ hs').symm

/-- When both channels have the same threshold, crossing is a symmetric relation. -/
theorem symm_of_add (h : IsCrossingRelated (sL + sR) sL sR F Fbar) :
    IsCrossingRelated (sL + sR) sL sR Fbar F := by
  simpa only [add_sub_cancel_left, add_sub_cancel_right] using h.symm

/-- Only the values on the two cut planes matter. -/
theorem congr (h : IsCrossingRelated σ sL sR F Fbar) (hF : EqOn G F (cutPlane sL sR))
    (hFbar : EqOn Gbar Fbar (cutPlane (σ - sR) (σ - sL))) :
    IsCrossingRelated σ sL sR G Gbar := fun s hs ↦ by
  rw [hFbar (sub_mem_cutPlane.mpr hs), h s hs, hF hs]

theorem add (h : IsCrossingRelated σ sL sR F Fbar) (h' : IsCrossingRelated σ sL sR G Gbar) :
    IsCrossingRelated σ sL sR (F + G) (Fbar + Gbar) := fun s hs ↦
  congrArg₂ (· + ·) (h s hs) (h' s hs)

theorem sub (h : IsCrossingRelated σ sL sR F Fbar) (h' : IsCrossingRelated σ sL sR G Gbar) :
    IsCrossingRelated σ sL sR (F - G) (Fbar - Gbar) := fun s hs ↦
  congrArg₂ (· - ·) (h s hs) (h' s hs)

theorem const_smul (h : IsCrossingRelated σ sL sR F Fbar) (c : ℂ) :
    IsCrossingRelated σ sL sR (c • F) (c • Fbar) := fun s hs ↦
  congrArg (c • ·) (h s hs)

/-- When both channels have the same threshold, the sum of the continuations of an amplitude and its
crossed-channel amplitude is even under crossing. -/
theorem add_crossed (h : IsCrossingRelated (sL + sR) sL sR F Fbar) :
    IsCrossingRelated (sL + sR) sL sR (F + Fbar) (F + Fbar) := by
  simpa only [add_comm Fbar F] using h.add h.symm_of_add

/-- When both channels have the same threshold, the difference of the continuations of an amplitude
and its crossed-channel amplitude is odd under crossing. -/
theorem sub_crossed (h : IsCrossingRelated (sL + sR) sL sR F Fbar) :
    IsCrossingRelated (sL + sR) sL sR (F - Fbar) (-(F - Fbar)) := by
  simpa only [neg_sub] using h.sub h.symm_of_add

/-- **Signature.** For amplitudes related by crossing, with the same threshold in both channels and
cuts that do not meet, the crossed-channel amplitude is `η` times the direct one on the right-hand
cut if and only if crossing takes the continuation `F` into `η F`. -/
theorem forall_eq_mul_iff (h : IsCrossingRelated (sL + sR) sL sR F Fbar) (hlt : sL < sR)
    (hF : IsCutPlaneContinuation sL sR F A) (hFbar : IsCutPlaneContinuation sL sR Fbar Abar)
    (η : ℂ) :
    (∀ x : ℝ, sR < x → Abar x = η * A x) ↔
      IsCrossingRelated (sL + sR) sL sR F (η • F) := by
  constructor
  · intro hη s hs
    have hev : (η • A) =ᶠ[𝓝 (sR + 1)] Abar := by
      filter_upwards [lt_mem_nhds (lt_add_one sR)] with x hx using (hη x hx).symm
    rw [(hF.const_smul η).eqOn_cutPlane hFbar hlt (lt_add_one sR) hev (add_sub_mem_cutPlane.mpr hs),
      h s hs]
  · intro hη x hx
    refine hFbar.eq_of_eqOn (hF.const_smul η) (fun z hz ↦ ?_) hx
    have hz' := add_sub_mem_cutPlane.mpr
      (upperHalfPlaneSet_subset_cutPlane (sL := sL) (sR := sR) hz)
    simpa using (h _ hz').trans (hη _ hz').symm

end IsCrossingRelated

/-- Let `F` and `Fbar` be related by crossing (`IsCrossingRelated`), let the cuts not meet, and let
`Fbar`, a continuation of the crossed-channel amplitude, be real between its cuts. If `Fbar` tends
to `c` at the real point `σ - x` from the upper half-plane, then `F` tends to `conj c` at the
crossed point `x` from the upper half-plane. The conjugate appears because crossing maps the upper
side of the real axis to the lower one. The points `x` include the branch points. -/
theorem IsCutPlaneContinuation.tendsto_conj_of_tendsto_crossed
    (hFbar : IsCutPlaneContinuation (σ - sR) (σ - sL) Fbar Abar)
    (h : IsCrossingRelated σ sL sR F Fbar) (hlt : sL < sR)
    (hreal : ∀ x ∈ Ioo (σ - sR) (σ - sL), (Fbar x).im = 0) {x : ℝ} {c : ℂ}
    (hc : Tendsto Fbar (𝓝[upperHalfPlaneSet] ((σ - x : ℝ) : ℂ)) (𝓝 c)) :
    Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (conj c)) := by
  have hmap : Tendsto (fun z : ℂ ↦ conj (σ - z)) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝[upperHalfPlaneSet] ((σ - x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · have hc : Continuous fun z : ℂ ↦ conj (σ - z) := by fun_prop
      simpa using hc.tendsto (x : ℂ)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  refine ((continuous_conj.tendsto _).comp (hc.comp hmap)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' := upperHalfPlaneSet_subset_cutPlane (sL := sL) (sR := sR) hz
  simp only [Function.comp_apply]
  rw [hFbar.apply_conj (sub_lt_sub_left hlt σ) hreal (sub_mem_cutPlane.mpr hz'), conj_conj, h z hz']

/-- **The left-hand cut.** Let `F` and `Fbar` be related by crossing (`IsCrossingRelated`), let the
cuts not meet, and let `Fbar`, the continuation of the crossed-channel amplitude `Abar`, be real
between its cuts. Then on the left-hand cut `x < sL` the boundary value of `F` from above is the
complex conjugate of `Abar` at the crossed energy `σ - x > σ - sL`. The conjugate appears because
crossing maps the upper side of the left-hand cut to the lower side of the right-hand cut. -/
theorem IsCutPlaneContinuation.tendsto_leftCut
    (hFbar : IsCutPlaneContinuation (σ - sR) (σ - sL) Fbar Abar)
    (h : IsCrossingRelated σ sL sR F Fbar) (hlt : sL < sR)
    (hreal : ∀ x ∈ Ioo (σ - sR) (σ - sL), (Fbar x).im = 0) {x : ℝ} (hx : x < sL) :
    Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (conj (Abar (σ - x)))) :=
  hFbar.tendsto_conj_of_tendsto_crossed h hlt hreal (hFbar.tendsto (σ - x) (sub_lt_sub_left hx σ))

/-! ### The elastic amplitude -/

/-- The sum `s + u = 2 m₁² + 2 m₂² - t` of the squared energies of the direct and the crossed
channel at momentum transfer `t`, for the elastic scattering of particles of masses `m₁` and
`m₂`. -/
def crossingSum (m₁ m₂ t : ℝ) : ℝ := 2 * m₁ ^ 2 + 2 * m₂ ^ 2 - t

theorem crossingSum_def (m₁ m₂ t : ℝ) : crossingSum m₁ m₂ t = 2 * m₁ ^ 2 + 2 * m₂ ^ 2 - t := (rfl)

variable {m₁ m₂ s₀ u₀ t : ℝ}

/-- When both channels have the threshold `(m₁ + m₂)²`, the cuts of the elastic amplitude do not
meet exactly for `-t < 4 m₁ m₂`. In particular they do not meet in the forward direction when both
masses are positive. -/
theorem crossingSum_sub_lt_iff :
    crossingSum m₁ m₂ t - (m₁ + m₂) ^ 2 < (m₁ + m₂) ^ 2 ↔ -t < 4 * m₁ * m₂ := by
  rw [crossingSum_def]
  constructor <;> intro h <;> linarith

/-- **Fixed-`t` analyticity** of the elastic amplitude `A s t` of particles of masses `m₁` and `m₂`,
with lowest thresholds `s₀` in the direct and `u₀` in the crossed channel: for every momentum
transfer `t ≤ 0`, `F t` is an analytic continuation of the amplitude to the `s`-plane with cuts from
the two thresholds. The threshold `u = u₀` lies at `s = crossingSum m₁ m₂ t - u₀`. This is an
assumption of analytic S-matrix theory, and it excludes poles.

Both thresholds are `(m₁ + m₂)²` if no lighter state couples to either channel. The crossed-channel
amplitude satisfies the hypothesis with `s₀` and `u₀` exchanged. -/
def IsFixedTAnalytic (m₁ m₂ s₀ u₀ : ℝ) (F : ℝ → ℂ → ℂ) (A : ℝ → ℝ → ℂ) : Prop :=
  ∀ t ≤ 0, IsCutPlaneContinuation (crossingSum m₁ m₂ t - u₀) s₀ (F t) fun s ↦ A s t

theorem isFixedTAnalytic_iff {F : ℝ → ℂ → ℂ} {A : ℝ → ℝ → ℂ} :
    IsFixedTAnalytic m₁ m₂ s₀ u₀ F A ↔
      ∀ t ≤ 0, IsCutPlaneContinuation (crossingSum m₁ m₂ t - u₀) s₀ (F t) fun s ↦ A s t := Iff.rfl

namespace IsFixedTAnalytic

variable {F G Fbar : ℝ → ℂ → ℂ} {A B Abar : ℝ → ℝ → ℂ}

/-- The continuation matters only on the cut plane at each `t ≤ 0`, and the amplitude only above the
threshold `s₀`. -/
theorem congr (hF : IsFixedTAnalytic m₁ m₂ s₀ u₀ F A)
    (hFG : ∀ t ≤ 0, EqOn (G t) (F t) (cutPlane (crossingSum m₁ m₂ t - u₀) s₀))
    (hAB : ∀ t ≤ 0, ∀ s, s₀ < s → B s t = A s t) : IsFixedTAnalytic m₁ m₂ s₀ u₀ G B :=
  fun t ht ↦ (hF t ht).congr (hFG t ht) (hAB t ht)

theorem add (hF : IsFixedTAnalytic m₁ m₂ s₀ u₀ F A) (hG : IsFixedTAnalytic m₁ m₂ s₀ u₀ G B) :
    IsFixedTAnalytic m₁ m₂ s₀ u₀ (F + G) (A + B) := fun t ht ↦ (hF t ht).add (hG t ht)

theorem sub (hF : IsFixedTAnalytic m₁ m₂ s₀ u₀ F A) (hG : IsFixedTAnalytic m₁ m₂ s₀ u₀ G B) :
    IsFixedTAnalytic m₁ m₂ s₀ u₀ (F - G) (A - B) := fun t ht ↦ (hF t ht).sub (hG t ht)

/-- Fixed-`t` analyticity is preserved by a factor that depends on `t`, such as the residue of a
Regge pole. -/
theorem smul (hF : IsFixedTAnalytic m₁ m₂ s₀ u₀ F A) (β : ℝ → ℂ) :
    IsFixedTAnalytic m₁ m₂ s₀ u₀ (fun t ↦ β t • F t) (fun s t ↦ β t * A s t) := fun t ht ↦
  (hF t ht).const_smul (β t)

/-- At each `t ≤ 0`, the amplitude in any interval of energies above threshold determines its
continuation to the upper half-plane. -/
theorem eqOn_upperHalfPlaneSet (hF : IsFixedTAnalytic m₁ m₂ s₀ u₀ F A)
    (hG : IsFixedTAnalytic m₁ m₂ s₀ u₀ G B) (ht : t ≤ 0) {a b : ℝ} (ha : s₀ ≤ a) (hab : a < b)
    (hAB : ∀ s ∈ Ioo a b, A s t = B s t) : EqOn (F t) (G t) upperHalfPlaneSet := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  exact (hF t ht).eqOn_upperHalfPlaneSet (hG t ht) (ha.trans_lt hx.1)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hAB)

/-- **Crossing of the elastic amplitude.** At a momentum transfer `t ≤ 0` where the cuts do not
meet, let `F t` and `Fbar t` be related by crossing (`IsCrossingRelated`), and let `Fbar t`, the
continuation of the crossed-channel amplitude `Abar`, be real between its cuts. Then the value of
`Abar` at a crossed-channel energy `u` above its threshold `u₀` is the complex conjugate of the
limit of `F t` from the upper half-plane at `s = 2 m₁² + 2 m₂² - t - u`, on the left-hand cut. -/
theorem tendsto_crossed (hFbar : IsFixedTAnalytic m₁ m₂ u₀ s₀ Fbar Abar) (ht : t ≤ 0)
    (hgap : crossingSum m₁ m₂ t - u₀ < s₀)
    (h : IsCrossingRelated (crossingSum m₁ m₂ t) (crossingSum m₁ m₂ t - u₀) s₀ (F t) (Fbar t))
    (hreal : ∀ x ∈ Ioo (crossingSum m₁ m₂ t - s₀) u₀, (Fbar t x).im = 0) {u : ℝ} (hu : u₀ < u) :
    Tendsto (F t) (𝓝[upperHalfPlaneSet] ((crossingSum m₁ m₂ t - u : ℝ) : ℂ))
      (𝓝 (conj (Abar u t))) := by
  have hcut := hFbar t ht
  rw [← sub_sub_cancel (crossingSum m₁ m₂ t) u₀] at hcut hreal
  simpa only [sub_sub_cancel] using
    hcut.tendsto_leftCut h hgap hreal (sub_lt_sub_left hu (crossingSum m₁ m₂ t))

end IsFixedTAnalytic

/-! ### An amplitude with both properties -/

/-- The amplitude `(sR - s) ^ α + η (s - sL) ^ α`, with a power-law branch point at each threshold.
Both powers are principal, and so real between the cuts for real `α`. -/
def twoCutPowerAmplitude (sL sR : ℝ) (α η s : ℂ) : ℂ := (sR - s) ^ α + η * (s - sL) ^ α

theorem twoCutPowerAmplitude_def (sL sR : ℝ) (α η s : ℂ) :
    twoCutPowerAmplitude sL sR α η s = (sR - s) ^ α + η * (s - sL) ^ α := (rfl)

/-- For real `α` and `η` the two-cut power amplitude is real between the cuts. -/
theorem im_twoCutPowerAmplitude_eq_zero (α η : ℝ) {x : ℝ} (hx : x ∈ Ioo sL sR) :
    (twoCutPowerAmplitude sL sR α η x).im = 0 := by
  rw [twoCutPowerAmplitude_def, ← ofReal_sub, ← ofReal_sub,
    ← ofReal_cpow (sub_nonneg.mpr hx.2.le), ← ofReal_cpow (sub_nonneg.mpr hx.1.le), ← ofReal_mul,
    ← ofReal_add, ofReal_im]

/-- For `η = ±1`, crossing takes the two-cut power amplitude into `η` times the one with the branch
points `σ - sR` and `σ - sL` of the crossed channel. For `σ = sL + sR` this is `η` times the same
amplitude. -/
theorem isCrossingRelated_twoCutPowerAmplitude (σ sL sR : ℝ) (α : ℂ) {η : ℂ} (hη : η * η = 1) :
    IsCrossingRelated σ sL sR (twoCutPowerAmplitude sL sR α η)
      (η • twoCutPowerAmplitude (σ - sR) (σ - sL) α η) := by
  intro s _
  have h₁ : ((σ - sL : ℝ) - (σ - s) : ℂ) = s - sL := by push_cast; ring
  have h₂ : (σ - s - (σ - sR : ℝ) : ℂ) = sR - s := by push_cast; ring
  rw [Pi.smul_apply, smul_eq_mul, twoCutPowerAmplitude_def, twoCutPowerAmplitude_def, h₁, h₂]
  linear_combination (sR - s : ℂ) ^ α * hη

/-- The two-cut power amplitude is holomorphic on the cut plane, with the boundary value
`(s - sR) ^ α e^{-iπα} + η (s - sL) ^ α` on the right-hand cut. When the cuts overlap the left-hand
branch point lies on the right-hand cut, and `α` must have positive real part for the boundary value
to exist there. -/
theorem isCutPlaneContinuation_twoCutPowerAmplitude {α : ℂ} (h : sR < sL → 0 < α.re) (η : ℂ) :
    IsCutPlaneContinuation sL sR (twoCutPowerAmplitude sL sR α η)
      fun s ↦ (s - sR : ℂ) ^ α * exp (-(Real.pi * I * α)) + η * (s - sL : ℂ) ^ α := by
  constructor
  · exact ((differentiableOn_id.const_sub _).cpow_const fun _ ↦ ofReal_sub_mem_slitPlane).add
      (((differentiableOn_id.sub_const _).cpow_const fun _ ↦ sub_ofReal_mem_slitPlane).const_mul η)
  · intro x hx
    refine (tendsto_ofReal_sub_cpow (Or.inl hx.ne')).add
      ((tendsto_sub_ofReal_cpow ?_).const_mul η)
    exact or_iff_not_imp_left.mpr fun hne ↦ h (not_not.mp hne ▸ hx)

/-- For a real exponent `α ≥ 0`, and `|s|` at least `|sL|` and `|sR|`, the two-cut power amplitude
is bounded by `(1 + |η|) (2 |s|) ^ α`. -/
theorem norm_twoCutPowerAmplitude_le {α : ℝ} (hα : 0 ≤ α) (η : ℂ) (hL : |sL| ≤ ‖s‖)
    (hR : |sR| ≤ ‖s‖) : ‖twoCutPowerAmplitude sL sR α η s‖ ≤ (1 + ‖η‖) * (2 * ‖s‖) ^ α := by
  have h₂ : ‖(s - sL : ℂ) ^ (α : ℂ)‖ ≤ (2 * ‖s‖) ^ α := by
    rw [norm_cpow_real, norm_sub_rev, ← norm_cpow_real]
    exact norm_ofReal_sub_cpow_le hα hL
  rw [twoCutPowerAmplitude_def, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_ofReal_sub_cpow_le hα hR) ?_)
  rw [norm_mul]
  gcongr

/-- For real `α` and `η` and a real point `x` with `sR ≤ x` and `sL ≤ x`, the imaginary part of
`(x - sR) ^ α e^{-iπα} + η (x - sL) ^ α` is `-sin(πα) (x - sR) ^ α`: only the branch point `sR`
contributes, the second term being real. This is an algebraic identity. The expression is the
boundary value on the right-hand cut that `isCutPlaneContinuation_twoCutPowerAmplitude` assigns
to the two-cut power amplitude, so wherever that boundary value exists the identity gives the
absorptive part, the imaginary part of the amplitude's upper boundary value. When the cuts
overlap the identity holds also at the left-hand branch point `x = sL` on the right-hand cut, a
singular point where the boundary value need not exist;
`isCutPlaneContinuation_twoCutPowerAmplitude` guarantees it there only for `α` of positive real
part. -/
theorem im_sub_cpow_mul_exp_add_mul_sub_cpow {α η x : ℝ} (hR : sR ≤ x) (hL : sL ≤ x) :
    ((x - sR : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α)) + η * (x - sL : ℂ) ^ (α : ℂ)).im =
      -Real.sin (Real.pi * α) * (x - sR) ^ α := by
  rw [add_im, im_sub_cpow_mul_exp hR, ← ofReal_sub x sL, ← ofReal_cpow (sub_nonneg.mpr hL),
    ← ofReal_mul, ofReal_im, add_zero]

/-- **Fixed-`t` analyticity of the two-cut power amplitude.** With the branch points of the elastic
amplitude it is analytic at every `t ≤ 0`, for an exponent `α t` that may depend on `t` as a Regge
trajectory does. The exponent need only have positive real part where the cuts overlap. For
`η * η = 1` this amplitude also has the crossing property, by
`isCrossingRelated_twoCutPowerAmplitude`, so the two hypotheses are consistent. -/
theorem isFixedTAnalytic_twoCutPowerAmplitude {α : ℝ → ℂ}
    (hα : ∀ t ≤ 0, s₀ < crossingSum m₁ m₂ t - u₀ → 0 < (α t).re) (η : ℂ) :
    IsFixedTAnalytic m₁ m₂ s₀ u₀
      (fun t ↦ twoCutPowerAmplitude (crossingSum m₁ m₂ t - u₀) s₀ (α t) η)
      fun s t ↦ (s - s₀ : ℂ) ^ α t * exp (-(Real.pi * I * α t)) +
        η * (s - (crossingSum m₁ m₂ t - u₀ : ℝ) : ℂ) ^ α t := fun t ht ↦
  isCutPlaneContinuation_twoCutPowerAmplitude (hα t ht) η

end EpsilonEridani.QFT.Scattering.Amplitude
