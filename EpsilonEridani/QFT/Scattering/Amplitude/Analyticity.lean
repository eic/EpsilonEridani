/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.BoundaryValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Analyticity and crossing of the elastic amplitude at fixed momentum transfer

The elastic amplitude `A(s, t)` of two spinless particles of masses `m₁` and `m₂` is taken as data,
a function `A : ℝ → ℝ → ℂ` of the squared centre-of-mass energy `s` and the momentum transfer
`t ≤ 0`. It is the Lorentz-invariant amplitude, defined by `S = 1 + i (2π)⁴ δ⁴(P_f - P_i) A`
between states normalised to `2E` particles per unit volume, for which the optical theorem at high
energy reads `Im A(s, 0) = s σ_tot`. Every statement below is linear in the amplitude, so it holds
in any normalisation that differs from this one by a constant. A normalisation that differs by a
factor depending on `s`, such as `A / (8π √s)`, has other analytic properties.

## The two hypotheses

Analytic S-matrix theory assumes two properties of the amplitude. They are **hypotheses, not
results**: they are not proved here, and appear as named propositions that theorems take as
arguments.

* *Fixed-`t` analyticity*, `IsFixedTAnalytic`. For each `t ≤ 0` the amplitude is the boundary value,
  from the upper half-plane, of a function `F t` holomorphic in the `s`-plane outside two cuts. The
  right-hand cut starts at the threshold `s = (m₁ + m₂)²`, and the left-hand cut at the threshold
  `u = (m₁ + m₂)²` of the crossed channel, where `s + t + u = 2 m₁² + 2 m₂²`. This excludes poles
  from bound states or single-particle exchange; an amplitude with such poles satisfies the
  hypothesis after they are subtracted. For `t < 0` the energies just above threshold are not
  physical, as `t` is then below its kinematic limit. The amplitude there is understood as its
  continuation in `s`, and `IsFixedTAnalytic.eqOn_upperHalfPlaneSet` shows that any interval of
  physical energies determines it.
* *Crossing*, `IsCrossingRelated`. The continuation `F` of the amplitude for `a b → a b` and the
  continuation `Fbar` of the amplitude for `a bbar → a bbar` are the same function, with `s` and `u`
  exchanged.

The definitions refer to a pair of branch points `sL` and `sR`, for the slice of the amplitude at
one value of `t`. The point crossed from `s` is `sL + sR - s`.

## Main definitions

* `cutPlane sL sR`: the complex plane without the cuts `(-∞, sL]` and `[sR, ∞)`.
* `IsCutPlaneContinuation sL sR F A`: `F` is holomorphic on the cut plane with boundary value `A`
  on the right-hand cut.
* `IsCrossingRelated sL sR F Fbar`: `Fbar (sL + sR - s) = F s` on the cut plane.
* `leftBranchPoint m₁ m₂ t` and `rightBranchPoint m₁ m₂`: the branch points of the elastic
  amplitude, and `IsFixedTAnalytic m₁ m₂ F A` the analyticity hypothesis for every `t ≤ 0`.
* `thresholdAmplitude sL sR α η`: the amplitude `(sR - s) ^ α + η (s - sL) ^ α`.

## Main results

* `IsCutPlaneContinuation.eqOn_cutPlane`: when the cuts do not meet, two amplitudes that agree at
  the energies near one point of the right-hand cut have the same continuation.
  `IsCutPlaneContinuation.eqOn_upperHalfPlaneSet` is the version on the upper half-plane, valid also
  when the cuts meet.
* `IsCutPlaneContinuation.tendsto_integral_im`: on a segment of the right-hand cut the imaginary
  part of the amplitude determines the real part, up to the integral of the continuation over the
  other sides of a box standing on the segment.
* `IsCutPlaneContinuation.apply_conj`: a continuation real between the cuts is hermitian analytic,
  `F (conj s) = conj (F s)`. Its discontinuity across the right-hand cut is then `2 i Im A`
  (`IsCutPlaneContinuation.tendsto_discontinuity`).
* `IsCutPlaneContinuation.tendsto_leftCut`: by crossing, the boundary value on the left-hand cut
  from above is the conjugate of the crossed-channel amplitude. `IsFixedTAnalytic.tendsto_crossed`
  states this for the elastic amplitude in terms of `s`, `t` and `u`.
* `IsCrossingRelated.forall_eq_mul_iff`: the crossed-channel amplitude is `η` times the direct one
  exactly when `F` goes into `η F` under crossing. Signature is this property with `η = ±1`, and
  `IsCrossingRelated.add` and `IsCrossingRelated.sub` split an amplitude into the two signatures.
* `isFixedTAnalytic_thresholdAmplitude` and `isCrossingRelated_thresholdAmplitude`: the threshold
  amplitude satisfies both hypotheses, for `η = ±1` and an exponent `α t` that may depend on `t`.
  Its boundary value is `(s - sR) ^ α e^{-iπα} + η (s - sL) ^ α`. When the two branch points
  coincide this is a power of the energy times `η + e^{-iπα}`, the signature factor of Regge
  theory.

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

variable {sL sR : ℝ} {F G Fbar Gbar : ℂ → ℂ} {A B Abar : ℝ → ℂ} {s : ℂ}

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

/-- Crossing `s ↦ sL + sR - s` exchanges the two cuts, and maps the cut plane to itself. -/
@[simp]
theorem add_sub_mem_cutPlane : (sL + sR - s : ℂ) ∈ cutPlane sL sR ↔ s ∈ cutPlane sL sR := by
  simp only [mem_cutPlane, sub_im, add_im, ofReal_im, sub_re, add_re, ofReal_re, mem_Ioo]
  constructor <;> rintro (h | h)
  · exact Or.inl fun h0 ↦ h (by simp [h0])
  · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
  · exact Or.inl fun h0 ↦ h (by simpa using h0)
  · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩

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

theorem add (hF : IsCutPlaneContinuation sL sR F A) (hG : IsCutPlaneContinuation sL sR G B) :
    IsCutPlaneContinuation sL sR (F + G) (A + B) :=
  ⟨hF.differentiableOn.add hG.differentiableOn, fun s hs ↦ (hF.tendsto s hs).add (hG.tendsto s hs)⟩

/-- A change of the normalisation of the amplitude by a constant does not affect analyticity. -/
theorem const_smul (hF : IsCutPlaneContinuation sL sR F A) (c : ℂ) :
    IsCutPlaneContinuation sL sR (c • F) (c • A) :=
  ⟨hF.differentiableOn.const_smul c, fun s hs ↦ (hF.tendsto s hs).const_smul c⟩

theorem differentiableOn_upperHalfPlaneSet (hF : IsCutPlaneContinuation sL sR F A) :
    DifferentiableOn ℂ F upperHalfPlaneSet :=
  hF.differentiableOn.mono upperHalfPlaneSet_subset_cutPlane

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
Cauchy integral of the *imaginary part* of the amplitude over `[a, b]`, plus the integral of the
continuation over the three other sides of the box `[a, b] × [0, h]`. The real part of this
statement is a dispersion relation on a finite contour. -/
theorem tendsto_integral_im (hF : IsCutPlaneContinuation sL sR F A) {a b h x : ℝ} (ha : sR < a)
    (hx : x ∈ Ioo a b) (hh : 0 < h) :
    Tendsto (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * (∫ y in a..b, ((A y).im : ℂ) / (y - w)) -
      (2 * Real.pi * I)⁻¹ *
        (upperBoxIntegral F a b h w - conj (upperBoxIntegral F a b h (conj w))))
      (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)) := by
  refine (hF.tendsto x (ha.trans hx.1)).congr' ?_
  have hnhds : re ⁻¹' Ioo a b ∩ im ⁻¹' Iio h ∈ 𝓝 (x : ℂ) :=
    ((isOpen_Ioo.preimage continuous_re).inter (isOpen_Iio.preimage continuous_im)).mem_nhds
      ⟨by simpa using hx, by simpa using hh⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with w hw hwx
  exact eq_integral_im_div_sub_of_tendsto hF.differentiableOn_upperHalfPlaneSet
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
  have hlim := (hF.tendsto x hx).sub ((continuous_conj.tendsto _).comp (hF.tendsto x hx))
  rw [sub_conj, ofReal_mul, ofReal_ofNat, mul_right_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [hF.apply_conj h hreal (upperHalfPlaneSet_subset_cutPlane hz), Function.comp_apply]

end IsCutPlaneContinuation

/-! ### Crossing -/

/-- The crossing relation at fixed momentum transfer: the continuation `Fbar` of the
crossed-channel amplitude, at the energy `sL + sR - s` crossed from `s`, equals the continuation `F`
of the direct one at `s`. This is an assumption of analytic S-matrix theory. -/
def IsCrossingRelated (sL sR : ℝ) (F Fbar : ℂ → ℂ) : Prop :=
  ∀ s ∈ cutPlane sL sR, Fbar (sL + sR - s) = F s

theorem isCrossingRelated_iff :
    IsCrossingRelated sL sR F Fbar ↔ ∀ s ∈ cutPlane sL sR, Fbar (sL + sR - s) = F s := Iff.rfl

namespace IsCrossingRelated

/-- Crossing twice returns to the direct channel. -/
theorem symm (h : IsCrossingRelated sL sR F Fbar) : IsCrossingRelated sL sR Fbar F := fun s hs ↦ by
  simpa using (h _ (add_sub_mem_cutPlane.mpr hs)).symm

/-- The sum of an amplitude and its crossed-channel amplitude is even under crossing: it has
positive signature. -/
theorem add (h : IsCrossingRelated sL sR F Fbar) :
    IsCrossingRelated sL sR (F + Fbar) (F + Fbar) := fun s hs ↦ by
  simp only [Pi.add_apply, h s hs, h.symm s hs, add_comm]

/-- The difference of an amplitude and its crossed-channel amplitude is odd under crossing: it has
negative signature. -/
theorem sub (h : IsCrossingRelated sL sR F Fbar) :
    IsCrossingRelated sL sR (F - Fbar) (-(F - Fbar)) := fun s hs ↦ by
  simp only [Pi.neg_apply, Pi.sub_apply, h s hs, h.symm s hs, neg_sub]

/-- **Signature.** For amplitudes related by crossing, whose cuts do not meet, the crossed-channel
amplitude is `η` times the direct one on the right-hand cut if and only if crossing takes the
continuation `F` into `η F`. -/
theorem forall_eq_mul_iff (h : IsCrossingRelated sL sR F Fbar) (hlt : sL < sR)
    (hF : IsCutPlaneContinuation sL sR F A) (hFbar : IsCutPlaneContinuation sL sR Fbar Abar)
    (η : ℂ) :
    (∀ x : ℝ, sR < x → Abar x = η * A x) ↔ IsCrossingRelated sL sR F (η • F) := by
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

/-- **The left-hand cut.** Let the crossed-channel amplitude `Abar` have a continuation real between
the cuts. Then on the left-hand cut `x < sL` the boundary value of `F` from above is the complex
conjugate of `Abar` at the crossed energy `sL + sR - x > sR`. The conjugate appears because crossing
maps the upper side of the left-hand cut to the lower side of the right-hand cut. -/
theorem IsCutPlaneContinuation.tendsto_leftCut (hFbar : IsCutPlaneContinuation sL sR Fbar Abar)
    (h : IsCrossingRelated sL sR F Fbar) (hlt : sL < sR)
    (hreal : ∀ x ∈ Ioo sL sR, (Fbar x).im = 0) {x : ℝ} (hx : x < sL) :
    Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (conj (Abar (sL + sR - x)))) := by
  have hmap : Tendsto (fun z : ℂ ↦ conj (sL + sR - z)) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝[upperHalfPlaneSet] ((sL + sR - x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · have hc : Continuous fun z : ℂ ↦ conj (sL + sR - z) := by fun_prop
      simpa using hc.tendsto (x : ℂ)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  refine ((continuous_conj.tendsto _).comp
    ((hFbar.tendsto (sL + sR - x) (by linarith)).comp hmap)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' := upperHalfPlaneSet_subset_cutPlane (sL := sL) (sR := sR) hz
  simp only [Function.comp_apply]
  rw [hFbar.apply_conj hlt hreal (add_sub_mem_cutPlane.mpr hz'), conj_conj, h z hz']

/-! ### The branch points of the elastic amplitude -/

/-- The threshold `s = (m₁ + m₂)²` of the direct channel. -/
def rightBranchPoint (m₁ m₂ : ℝ) : ℝ := (m₁ + m₂) ^ 2

theorem rightBranchPoint_def (m₁ m₂ : ℝ) : rightBranchPoint m₁ m₂ = (m₁ + m₂) ^ 2 := (rfl)

/-- The position `s = (m₁ - m₂)² - t` in the `s`-plane of the threshold `u = (m₁ + m₂)²` of the
crossed channel. -/
def leftBranchPoint (m₁ m₂ t : ℝ) : ℝ := (m₁ - m₂) ^ 2 - t

theorem leftBranchPoint_def (m₁ m₂ t : ℝ) : leftBranchPoint m₁ m₂ t = (m₁ - m₂) ^ 2 - t := (rfl)

variable {m₁ m₂ t : ℝ}

/-- The energies `s` and `leftBranchPoint m₁ m₂ t + rightBranchPoint m₁ m₂ - s` related by crossing
are the Mandelstam variables `s` and `u`, as `s + t + u = 2 m₁² + 2 m₂²`. -/
theorem leftBranchPoint_add_rightBranchPoint (m₁ m₂ t : ℝ) :
    leftBranchPoint m₁ m₂ t + rightBranchPoint m₁ m₂ = 2 * m₁ ^ 2 + 2 * m₂ ^ 2 - t := by
  rw [leftBranchPoint_def, rightBranchPoint_def]
  ring

/-- The cuts of the elastic amplitude do not meet exactly for `-t < 4 m₁ m₂`. In particular they do
not meet in the forward direction when both masses are positive. -/
theorem leftBranchPoint_lt_rightBranchPoint_iff :
    leftBranchPoint m₁ m₂ t < rightBranchPoint m₁ m₂ ↔ -t < 4 * m₁ * m₂ := by
  rw [leftBranchPoint_def, rightBranchPoint_def]
  constructor <;> intro h <;> linarith

/-- **Fixed-`t` analyticity** of the elastic amplitude `A s t` of particles of masses `m₁` and `m₂`:
for every momentum transfer `t ≤ 0`, `F t` is an analytic continuation of the amplitude to the
`s`-plane with cuts from the thresholds of the direct and the crossed channel. This is an assumption
of analytic S-matrix theory. -/
def IsFixedTAnalytic (m₁ m₂ : ℝ) (F : ℝ → ℂ → ℂ) (A : ℝ → ℝ → ℂ) : Prop :=
  ∀ t ≤ 0, IsCutPlaneContinuation (leftBranchPoint m₁ m₂ t) (rightBranchPoint m₁ m₂) (F t)
    fun s ↦ A s t

theorem isFixedTAnalytic_iff {F : ℝ → ℂ → ℂ} {A : ℝ → ℝ → ℂ} :
    IsFixedTAnalytic m₁ m₂ F A ↔ ∀ t ≤ 0, IsCutPlaneContinuation (leftBranchPoint m₁ m₂ t)
      (rightBranchPoint m₁ m₂) (F t) fun s ↦ A s t := Iff.rfl

/-- At each `t ≤ 0`, the amplitude in any interval of energies above threshold determines its
continuation to the upper half-plane. -/
theorem IsFixedTAnalytic.eqOn_upperHalfPlaneSet {F G : ℝ → ℂ → ℂ} {A B : ℝ → ℝ → ℂ}
    (hF : IsFixedTAnalytic m₁ m₂ F A) (hG : IsFixedTAnalytic m₁ m₂ G B) (ht : t ≤ 0) {a b : ℝ}
    (ha : (m₁ + m₂) ^ 2 ≤ a) (hab : a < b) (hAB : ∀ s ∈ Ioo a b, A s t = B s t) :
    EqOn (F t) (G t) upperHalfPlaneSet := by
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.mpr hab
  exact (hF t ht).eqOn_upperHalfPlaneSet (hG t ht)
    ((rightBranchPoint_def m₁ m₂).trans_le ha |>.trans_lt hs₀.1)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hAB)

/-- **Crossing of the elastic amplitude.** For `-t < 4 m₁ m₂`, let the crossed-channel amplitude
`Abar` have a continuation real between the cuts. Then its value at a crossed-channel energy `u`
above threshold is the complex conjugate of the limit of `F t` at `s = 2 m₁² + 2 m₂² - t - u`. -/
theorem IsFixedTAnalytic.tendsto_crossed {F Fbar : ℝ → ℂ → ℂ} {Abar : ℝ → ℝ → ℂ}
    (hFbar : IsFixedTAnalytic m₁ m₂ Fbar Abar) (ht : t ≤ 0) (hmt : -t < 4 * m₁ * m₂)
    (h : IsCrossingRelated (leftBranchPoint m₁ m₂ t) (rightBranchPoint m₁ m₂) (F t) (Fbar t))
    (hreal : ∀ x ∈ Ioo (leftBranchPoint m₁ m₂ t) (rightBranchPoint m₁ m₂), (Fbar t x).im = 0)
    {u : ℝ} (hu : (m₁ + m₂) ^ 2 < u) :
    Tendsto (F t) (𝓝[upperHalfPlaneSet] ((2 * m₁ ^ 2 + 2 * m₂ ^ 2 - t - u : ℝ) : ℂ))
      (𝓝 (conj (Abar u t))) := by
  rw [← rightBranchPoint_def] at hu
  rw [← leftBranchPoint_add_rightBranchPoint]
  simpa using (hFbar t ht).tendsto_leftCut h (leftBranchPoint_lt_rightBranchPoint_iff.mpr hmt)
    hreal (x := leftBranchPoint m₁ m₂ t + rightBranchPoint m₁ m₂ - u) (by linarith)

/-! ### An amplitude with both properties -/

/-- The amplitude `(sR - s) ^ α + η (s - sL) ^ α`, with a power-law branch point at each threshold.
Both powers are principal, and so real between the cuts for real `α`. -/
def thresholdAmplitude (sL sR : ℝ) (α η s : ℂ) : ℂ := (sR - s) ^ α + η * (s - sL) ^ α

theorem thresholdAmplitude_def (sL sR : ℝ) (α η s : ℂ) :
    thresholdAmplitude sL sR α η s = (sR - s) ^ α + η * (s - sL) ^ α := (rfl)

/-- For real `α` and `η` the threshold amplitude is real between the cuts. -/
theorem im_thresholdAmplitude_eq_zero (α η : ℝ) {x : ℝ} (hx : x ∈ Ioo sL sR) :
    (thresholdAmplitude sL sR α η x).im = 0 := by
  rw [thresholdAmplitude_def, ← ofReal_sub, ← ofReal_sub,
    ← ofReal_cpow (sub_nonneg.mpr hx.2.le), ← ofReal_cpow (sub_nonneg.mpr hx.1.le), ← ofReal_mul,
    ← ofReal_add, ofReal_im]

/-- For `η = ±1`, crossing takes the threshold amplitude into `η` times itself. -/
theorem isCrossingRelated_thresholdAmplitude (sL sR : ℝ) (α : ℂ) {η : ℂ} (hη : η * η = 1) :
    IsCrossingRelated sL sR (thresholdAmplitude sL sR α η) (η • thresholdAmplitude sL sR α η) := by
  intro s _
  have h₁ : (sR - (sL + sR - s) : ℂ) = s - sL := by ring
  have h₂ : (sL + sR - s - sL : ℂ) = sR - s := by ring
  rw [Pi.smul_apply, smul_eq_mul, thresholdAmplitude_def, thresholdAmplitude_def, h₁, h₂]
  linear_combination (sR - s : ℂ) ^ α * hη

/-- As `z` tends from the upper half-plane to a point `x > sR`, the power `(sR - z) ^ α` acquires
the phase `e^{-iπα}`. -/
private theorem tendsto_sub_cpow (α : ℂ) {x : ℝ} (hx : sR < x) :
    Tendsto (fun z : ℂ ↦ (sR - z) ^ α) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 ((x - sR : ℂ) ^ α * exp (-(Real.pi * I * α)))) := by
  have hpos : 0 < x - sR := sub_pos.mpr hx
  have hmap : Tendsto (fun z : ℂ ↦ (sR - z : ℂ)) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝[{z | z.im < 0}] (sR - x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · exact (continuous_const.sub continuous_id).tendsto _
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  have hlog := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (sR - x : ℂ))
    (by simpa using hx) (by simp)).comp hmap
  have hnorm : ‖(sR - x : ℂ)‖ = x - sR := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hpos]
  have hne : (x - sR : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hval : (x - sR : ℂ) ^ α * exp (-(Real.pi * I * α)) =
      exp ((Real.log ‖(sR - x : ℂ)‖ - Real.pi * I) * α) := by
    rw [cpow_def_of_ne_zero hne, ← exp_add, hnorm, ofReal_log hpos.le, ofReal_sub]
    ring_nf
  rw [hval]
  refine ((continuous_exp.tendsto _).comp (hlog.mul_const α)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : (sR - z : ℂ) ≠ 0 := fun h0 ↦ (ne_of_gt hz) (by simpa using congrArg im h0)
  simp only [Function.comp_apply, cpow_def_of_ne_zero hz0]

/-- The principal power `(z - sL) ^ α` is continuous from the upper half-plane at every real point
except the branch point, and there too if `α` has positive real part. -/
private theorem tendsto_sub_cpow_of_ne_or_re_pos {α : ℂ} {x : ℝ} (hx : x ≠ sL ∨ 0 < α.re) :
    Tendsto (fun z : ℂ ↦ (z - sL) ^ α) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 ((x - sL : ℂ) ^ α)) := by
  have hsub : ContinuousAt (fun z : ℂ ↦ z - sL) x := by fun_prop
  rcases lt_or_ge x sL with hlt | hge
  · have hne : (x - sL : ℂ) ≠ 0 := by exact_mod_cast (sub_neg.mpr hlt).ne
    have hmap : Tendsto (fun z : ℂ ↦ z - sL) (𝓝[upperHalfPlaneSet] (x : ℂ))
        (𝓝[{z | 0 ≤ z.im}] (x - sL : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using le_of_lt (α := ℝ) hz⟩
    have hlog := (continuousWithinAt_log_of_re_neg_of_im_zero (z := (x - sL : ℂ))
      (by simpa using hlt) (by simp)).tendsto.comp hmap
    rw [cpow_def_of_ne_zero hne]
    refine ((continuous_exp.tendsto _).comp (hlog.mul_const α)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : (z - sL : ℂ) ≠ 0 := fun h0 ↦ (ne_of_gt hz) (by simpa using congrArg im h0)
    simp only [Function.comp_apply, cpow_def_of_ne_zero hz0]
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rcases hx with hx | hα
    · exact ((continuousAt_cpow_const (Or.inl (by simpa using hge.lt_of_ne' hx))).comp
        (f := fun z : ℂ ↦ z - sL) hsub).tendsto
    · exact ((continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hge)) hα).comp
        (f := fun z : ℂ ↦ z - sL) hsub).tendsto

/-- The threshold amplitude is holomorphic on the cut plane, with the boundary value
`(s - sR) ^ α e^{-iπα} + η (s - sL) ^ α` on the right-hand cut. When the cuts overlap the left-hand
branch point lies on the right-hand cut, and `α` must have positive real part for the boundary value
to exist there. -/
theorem isCutPlaneContinuation_thresholdAmplitude {α : ℂ} (h : sR < sL → 0 < α.re) (η : ℂ) :
    IsCutPlaneContinuation sL sR (thresholdAmplitude sL sR α η)
      fun s ↦ (s - sR : ℂ) ^ α * exp (-(Real.pi * I * α)) + η * (s - sL : ℂ) ^ α := by
  constructor
  · have hR : ∀ s ∈ cutPlane sL sR, (sR - s : ℂ) ∈ slitPlane := fun s hs ↦ by
      rcases hs with hs | hs
      · exact Or.inr (by simpa using hs)
      · exact Or.inl (by simpa using hs.2)
    have hL : ∀ s ∈ cutPlane sL sR, (s - sL : ℂ) ∈ slitPlane := fun s hs ↦ by
      rcases hs with hs | hs
      · exact Or.inr (by simpa using hs)
      · exact Or.inl (by simpa using hs.1)
    exact ((differentiableOn_id.const_sub _).cpow_const hR).add
      (((differentiableOn_id.sub_const _).cpow_const hL).const_mul η)
  · intro x hx
    refine (tendsto_sub_cpow α hx).add ((tendsto_sub_cpow_of_ne_or_re_pos ?_).const_mul η)
    exact or_iff_not_imp_left.mpr fun hne ↦ h (not_not.mp hne ▸ hx)

/-- **The two hypotheses are consistent.** The threshold amplitude with the branch points of the
elastic amplitude is analytic at every `t ≤ 0`, for an exponent `α t` that may depend on `t` as a
Regge trajectory does. The exponent need only have positive real part where the cuts overlap. -/
theorem isFixedTAnalytic_thresholdAmplitude {α : ℝ → ℂ}
    (hα : ∀ t, 4 * m₁ * m₂ < -t → 0 < (α t).re) (η : ℂ) :
    IsFixedTAnalytic m₁ m₂
      (fun t ↦ thresholdAmplitude (leftBranchPoint m₁ m₂ t) (rightBranchPoint m₁ m₂) (α t) η)
      fun s t ↦ (s - rightBranchPoint m₁ m₂ : ℂ) ^ α t * exp (-(Real.pi * I * α t)) +
        η * (s - leftBranchPoint m₁ m₂ t : ℂ) ^ α t := fun t _ ↦
  isCutPlaneContinuation_thresholdAmplitude (fun h ↦ hα t (by
    rw [leftBranchPoint_def, rightBranchPoint_def] at h
    linarith)) η

end EpsilonEridani.QFT.Scattering.Amplitude
