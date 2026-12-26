/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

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
`t ≤ 0`. It is the Lorentz-invariant amplitude, defined by `S = 1 + i (2π)⁴ δ⁴(P_f - P_i) A`
between states normalised to `2E` particles per unit volume, for which the optical theorem at high
energy reads `Im A(s, 0) = s σ_tot`. Analyticity and crossing are preserved when the amplitude is
multiplied by any constant. The statements that involve its imaginary part, its complex conjugate or
its reality between the cuts are preserved only by real constants, and so do not hold as they stand
for `i A`. A normalisation that differs by a factor depending on `s`, such as `A / (8π √s)`, has
other analytic properties.

## The two hypotheses

Analytic S-matrix theory assumes two properties of the amplitude. They are **hypotheses, not
results**: they are not proved here, and appear as named propositions that theorems take as
arguments.

* *Fixed-`t` analyticity*, `IsFixedTAnalytic`. For each `t ≤ 0` the amplitude is the boundary value,
  from the upper half-plane, of a function `F t` holomorphic in the `s`-plane outside two cuts. The
  right-hand cut starts at the threshold `s = (m₁ + m₂)²`, and the left-hand cut at the threshold
  `u = (m₁ + m₂)²` of the crossed channel, where `s + t + u = 2 m₁² + 2 m₂²`. The hypothesis thus
  assumes that `(m₁ + m₂)²` is the lowest threshold in *both* channels. It fails when either channel
  couples to a lighter multiparticle state, as in `p p` and `p pbar` scattering: `p pbar`
  annihilates into pions, so its cut starts at a pion threshold far below `4 m_p²`, and this is the
  right-hand cut for `p pbar` and the left-hand cut for `p p`. For such a process the results on
  `IsCutPlaneContinuation`, whose branch points are arbitrary, apply with the actual thresholds. The
  hypothesis also excludes poles from bound states or single-particle exchange; when the thresholds
  are as assumed, an amplitude with such poles can satisfy it after they are subtracted.
  For `t < 0` the energies just above threshold are not physical, as `t` is then below its kinematic
  limit. The amplitude there is understood as its continuation in `s`, and
  `IsFixedTAnalytic.eqOn_upperHalfPlaneSet` shows that any interval of physical energies determines
  it.
* *Crossing*, `IsCrossingRelated`. The continuation `F` of the amplitude for `a b → a b` and the
  continuation `Fbar` of the amplitude for `a bbar → a bbar` are the same function, with `s` and `u`
  exchanged. The relation has content only when the cuts do not meet, `sL < sR`, which for the
  elastic amplitude is `-t < 4 m₁ m₂`. It ties the values of `Fbar` in the upper half-plane to those
  of `F` in the lower one, and only the gap between the cuts connects these to the boundary value of
  `F` from above. When the cuts touch or overlap, a continuation may be replaced by any other
  holomorphic function in the lower half-plane, and any two amplitudes with continuations have
  continuations related by crossing.

The definitions refer to a pair of branch points `sL` and `sR`, for the slice of the amplitude at
one value of `t`. The point crossed from `s` is `sL + sR - s`.

## Main definitions

* `cutPlane sL sR`: the complex plane without the cuts `(-∞, sL]` and `[sR, ∞)`.
* `IsCutPlaneContinuation sL sR F A`: `F` is holomorphic on the cut plane with boundary value `A`
  on the right-hand cut.
* `IsCrossingRelated sL sR F Fbar`: `Fbar (sL + sR - s) = F s` on the cut plane. It constrains the
  amplitudes only for `sL < sR`.
* `leftBranchPoint m₁ m₂ t` and `rightBranchPoint m₁ m₂`: the branch points of the elastic
  amplitude, and `IsFixedTAnalytic m₁ m₂ F A` the analyticity hypothesis for every `t ≤ 0`.
* `twoCutPowerAmplitude sL sR α η`: the amplitude `(sR - s) ^ α + η (s - sL) ^ α`.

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
* `IsCutPlaneContinuation.tendsto_leftCut`: when the cuts do not meet and the crossed-channel
  continuation is real between them, crossing makes the boundary value on the left-hand cut from
  above the conjugate of the crossed-channel amplitude. `IsFixedTAnalytic.tendsto_crossed`
  states this for the elastic amplitude in terms of `s`, `t` and `u`.
* `IsCrossingRelated.forall_eq_mul_iff`: when the cuts do not meet, the crossed-channel amplitude is
  `η` times the direct one exactly when `F` goes into `η F` under crossing. For `sL < sR`, signature
  is this property with `η = ±1`. `IsCrossingRelated.add_crossed` and
  `IsCrossingRelated.sub_crossed` split an amplitude into a part even and a part odd under crossing.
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
theorem continuousOn (hF : IsCutPlaneContinuation sL sR F A) : ContinuousOn A (Ioi sR) :=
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
sides of the box `[a, b] × [0, h]`. The real part of this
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
of the direct one at `s`. This is an assumption of analytic S-matrix theory.

The relation constrains the amplitudes only for `sL < sR`, when the cuts do not meet. For `sR ≤ sL`
the values of a continuation in the lower half-plane are independent of the amplitude, and any two
amplitudes that have continuations have continuations related in this way. -/
def IsCrossingRelated (sL sR : ℝ) (F Fbar : ℂ → ℂ) : Prop :=
  ∀ s ∈ cutPlane sL sR, Fbar (sL + sR - s) = F s

theorem isCrossingRelated_iff :
    IsCrossingRelated sL sR F Fbar ↔ ∀ s ∈ cutPlane sL sR, Fbar (sL + sR - s) = F s := Iff.rfl

namespace IsCrossingRelated

/-- Crossing twice returns to the direct channel. -/
theorem symm (h : IsCrossingRelated sL sR F Fbar) : IsCrossingRelated sL sR Fbar F := fun s hs ↦ by
  simpa using (h _ (add_sub_mem_cutPlane.mpr hs)).symm

theorem add (h : IsCrossingRelated sL sR F Fbar) (h' : IsCrossingRelated sL sR G Gbar) :
    IsCrossingRelated sL sR (F + G) (Fbar + Gbar) := fun s hs ↦
  congrArg₂ (· + ·) (h s hs) (h' s hs)

theorem sub (h : IsCrossingRelated sL sR F Fbar) (h' : IsCrossingRelated sL sR G Gbar) :
    IsCrossingRelated sL sR (F - G) (Fbar - Gbar) := fun s hs ↦
  congrArg₂ (· - ·) (h s hs) (h' s hs)

theorem const_smul (h : IsCrossingRelated sL sR F Fbar) (c : ℂ) :
    IsCrossingRelated sL sR (c • F) (c • Fbar) := fun s hs ↦
  congrArg (c • ·) (h s hs)

/-- The sum of the continuations of an amplitude and its crossed-channel amplitude is even under
crossing. -/
theorem add_crossed (h : IsCrossingRelated sL sR F Fbar) :
    IsCrossingRelated sL sR (F + Fbar) (F + Fbar) := by
  simpa only [add_comm Fbar F] using h.add h.symm

/-- The difference of the continuations of an amplitude and its crossed-channel amplitude is odd
under crossing. -/
theorem sub_crossed (h : IsCrossingRelated sL sR F Fbar) :
    IsCrossingRelated sL sR (F - Fbar) (-(F - Fbar)) := by
  simpa only [neg_sub] using h.sub h.symm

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
of analytic S-matrix theory.

It takes `(m₁ + m₂)²` to be the lowest threshold in both channels, and it excludes poles. It fails
when either channel couples to a lighter multiparticle state, as in `p p` and `p pbar` scattering,
where `p pbar` annihilates into pions. `IsCutPlaneContinuation` allows other branch points. -/
def IsFixedTAnalytic (m₁ m₂ : ℝ) (F : ℝ → ℂ → ℂ) (A : ℝ → ℝ → ℂ) : Prop :=
  ∀ t ≤ 0, IsCutPlaneContinuation (leftBranchPoint m₁ m₂ t) (rightBranchPoint m₁ m₂) (F t)
    fun s ↦ A s t

theorem isFixedTAnalytic_iff {F : ℝ → ℂ → ℂ} {A : ℝ → ℝ → ℂ} :
    IsFixedTAnalytic m₁ m₂ F A ↔ ∀ t ≤ 0, IsCutPlaneContinuation (leftBranchPoint m₁ m₂ t)
      (rightBranchPoint m₁ m₂) (F t) fun s ↦ A s t := Iff.rfl

namespace IsFixedTAnalytic

variable {F G : ℝ → ℂ → ℂ} {A B : ℝ → ℝ → ℂ}

theorem add (hF : IsFixedTAnalytic m₁ m₂ F A) (hG : IsFixedTAnalytic m₁ m₂ G B) :
    IsFixedTAnalytic m₁ m₂ (F + G) (A + B) := fun t ht ↦ (hF t ht).add (hG t ht)

theorem sub (hF : IsFixedTAnalytic m₁ m₂ F A) (hG : IsFixedTAnalytic m₁ m₂ G B) :
    IsFixedTAnalytic m₁ m₂ (F - G) (A - B) := fun t ht ↦ (hF t ht).sub (hG t ht)

/-- Fixed-`t` analyticity is preserved by a factor that depends on `t`, such as the residue of a
Regge pole. -/
theorem smul (hF : IsFixedTAnalytic m₁ m₂ F A) (β : ℝ → ℂ) :
    IsFixedTAnalytic m₁ m₂ (fun t ↦ β t • F t) (fun s t ↦ β t * A s t) := fun t ht ↦
  (hF t ht).const_smul (β t)

end IsFixedTAnalytic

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
above threshold is the complex conjugate of the limit of `F t` from the upper half-plane at
`s = 2 m₁² + 2 m₂² - t - u`, on the left-hand cut. -/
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
def twoCutPowerAmplitude (sL sR : ℝ) (α η s : ℂ) : ℂ := (sR - s) ^ α + η * (s - sL) ^ α

theorem twoCutPowerAmplitude_def (sL sR : ℝ) (α η s : ℂ) :
    twoCutPowerAmplitude sL sR α η s = (sR - s) ^ α + η * (s - sL) ^ α := (rfl)

/-- For real `α` and `η` the two-cut power amplitude is real between the cuts. -/
theorem im_twoCutPowerAmplitude_eq_zero (α η : ℝ) {x : ℝ} (hx : x ∈ Ioo sL sR) :
    (twoCutPowerAmplitude sL sR α η x).im = 0 := by
  rw [twoCutPowerAmplitude_def, ← ofReal_sub, ← ofReal_sub,
    ← ofReal_cpow (sub_nonneg.mpr hx.2.le), ← ofReal_cpow (sub_nonneg.mpr hx.1.le), ← ofReal_mul,
    ← ofReal_add, ofReal_im]

/-- For `η = ±1`, crossing takes the two-cut power amplitude into `η` times itself. -/
theorem isCrossingRelated_twoCutPowerAmplitude (sL sR : ℝ) (α : ℂ) {η : ℂ} (hη : η * η = 1) :
    IsCrossingRelated sL sR (twoCutPowerAmplitude sL sR α η)
      (η • twoCutPowerAmplitude sL sR α η) := by
  intro s _
  have h₁ : (sR - (sL + sR - s) : ℂ) = s - sL := by ring
  have h₂ : (sL + sR - s - sL : ℂ) = sR - s := by ring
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
    refine (tendsto_ofReal_sub_cpow_mul_exp (Or.inl hx.ne')).add
      ((tendsto_sub_ofReal_cpow ?_).const_mul η)
    exact or_iff_not_imp_left.mpr fun hne ↦ h (not_not.mp hne ▸ hx)

/-- **Fixed-`t` analyticity of the two-cut power amplitude.** With the branch points of the elastic
amplitude it is analytic at every `t ≤ 0`, for an exponent `α t` that may depend on `t` as a Regge
trajectory does. The exponent need only have positive real part where the cuts overlap. For
`η * η = 1` this amplitude also has the crossing property, by
`isCrossingRelated_twoCutPowerAmplitude`, so the two hypotheses are consistent. -/
theorem isFixedTAnalytic_twoCutPowerAmplitude {α : ℝ → ℂ}
    (hα : ∀ t, 4 * m₁ * m₂ < -t → 0 < (α t).re) (η : ℂ) :
    IsFixedTAnalytic m₁ m₂
      (fun t ↦ twoCutPowerAmplitude (leftBranchPoint m₁ m₂ t) (rightBranchPoint m₁ m₂) (α t) η)
      fun s t ↦ (s - rightBranchPoint m₁ m₂ : ℂ) ^ α t * exp (-(Real.pi * I * α t)) +
        η * (s - leftBranchPoint m₁ m₂ t : ℂ) ^ α t := fun t _ ↦
  isCutPlaneContinuation_twoCutPowerAmplitude (fun h ↦ hα t (by
    rw [leftBranchPoint_def, rightBranchPoint_def] at h
    linarith)) η

end EpsilonEridani.QFT.Scattering.Amplitude
