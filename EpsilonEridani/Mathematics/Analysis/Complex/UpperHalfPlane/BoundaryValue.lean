/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ExtendFrom
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Residue.Rectangle

/-!
# Functions on the upper half-plane with boundary values on part of the real line

Let `F` be holomorphic on the open upper half-plane, and suppose that `F z → A x` as `z` tends to
`x` from the upper half-plane, for the points `x` of some subset of the real line. No assumption is
made at the other real points, nor on the growth of `F`.

* The boundary values are continuous on any set of real points at which they are attained
  (`continuousOn_of_tendsto_upperHalfPlaneSet`).
* The boundary values on an arbitrarily short interval determine `F`: two such functions whose
  boundary values agree near one real point are equal (`eqOn_upperHalfPlaneSet_of_tendsto_sub`).
* If `F (conj z) = conj (F z)`, the difference `F z - F (conj z)` of the values on the two sides of
  the real line tends to `2 i` times the imaginary part of the boundary value
  (`tendsto_sub_apply_conj`).
* On a box `[a, b] × [0, h]` standing on the real line, Cauchy's formula expresses `F w` through the
  boundary value `A` on `[a, b]` and the integral of `F z / (z - w)` over the three other sides,
  `upperBoxIntegral F a b h w`. The same integral at the conjugate point, which lies outside the
  box, vanishes. The difference of the first formula and the conjugate of the second contains only
  the imaginary part of `A`, and their sum only the real part. So either part of the boundary value
  on `[a, b]`, together with the values of `F` on the three sides inside the half-plane, determines
  `F` in the box (`eq_integral_im_div_sub_sub_upperBoxIntegral` and
  `eq_integral_re_div_sub_sub_upperBoxIntegral`).

The last statement is a dispersion relation on a finite contour. When `F` decays fast enough for
the three sides to be sent to infinity, `upperBoxIntegral` tends to zero and what is left is the
usual dispersion relation, in which the imaginary part on the real line determines `F`.

## References

* E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Oxford University
  Press (1948), ch. V.
* H. M. Nussenzveig, *Causality and Dispersion Relations*, Academic Press (1972), ch. 1.
-/

public section

namespace EpsilonEridani

open Complex ComplexConjugate Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {F G : ℂ → ℂ} {A : ℝ → ℂ}

/-! ### The extension by boundary values -/

/-- The points of the closed upper half-plane are limits of points of the open one. -/
theorem mem_closure_upperHalfPlaneSet {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure upperHalfPlaneSet := by
  rw [upperHalfPlaneSet, closure_setOfPred_lt_im]
  exact hz

/-- Two functions that are equal on the open upper half-plane are equal at every point of the closed
one at which both are continuous from the open half-plane. -/
theorem eq_of_eqOn_upperHalfPlaneSet {z : ℂ} (hz : 0 ≤ z.im) (h : EqOn F G upperHalfPlaneSet)
    (hF : ContinuousWithinAt F upperHalfPlaneSet z)
    (hG : ContinuousWithinAt G upperHalfPlaneSet z) : F z = G z :=
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_upperHalfPlaneSet hz)
  tendsto_nhds_unique_of_eventuallyEq hF.tendsto hG.tendsto
    (h.eventuallyEq_of_mem self_mem_nhdsWithin)

/-- The extension of `F` by its limits takes the boundary value at a real point where there is
one. -/
theorem extendFrom_upperHalfPlaneSet_ofReal {x : ℝ} {c : ℂ}
    (h : Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 c)) :
    extendFrom upperHalfPlaneSet F x = c :=
  extendFrom_eq (mem_closure_upperHalfPlaneSet (ofReal_im x).ge) h

/-- The extension of `F` by its limits is continuous on every subset of the closed upper half-plane
at whose real points `F` has a limit. -/
theorem continuousOn_extendFrom_upperHalfPlaneSet (hF : ContinuousOn F upperHalfPlaneSet)
    {B : Set ℂ} (hB : ∀ z ∈ B, 0 ≤ z.im)
    (h : ∀ x : ℝ, (x : ℂ) ∈ B → Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x))) :
    ContinuousOn (extendFrom upperHalfPlaneSet F) B := by
  refine continuousOn_extendFrom (fun z hz ↦ mem_closure_upperHalfPlaneSet (hB z hz)) fun z hz ↦ ?_
  rcases (hB z hz).lt_or_eq with him | him
  · exact ⟨F z, hF z him⟩
  · have hre : (z.re : ℂ) = z := Complex.ext rfl (by simp [← him])
    exact ⟨A z.re, hre ▸ h z.re (hre.symm ▸ hz)⟩

/-- **Boundary values are continuous.** If `F`, continuous on the upper half-plane, tends to `A x`
at every point `x` of a set `S` of real numbers, then `A` is continuous on `S`. -/
theorem continuousOn_of_tendsto_upperHalfPlaneSet (hF : ContinuousOn F upperHalfPlaneSet)
    {S : Set ℝ} (hA : ∀ x ∈ S, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x))) :
    ContinuousOn A S := by
  have hE := (continuousOn_extendFrom_upperHalfPlaneSet (B := (↑) '' S) (A := A) hF
    (by rintro _ ⟨x, _, rfl⟩; simp) (by rintro x ⟨y, hy, hxy⟩; exact hA x (by simp_all))).comp
    continuous_ofReal.continuousOn (mapsTo_image _ _)
  exact hE.congr fun x hx ↦ (extendFrom_upperHalfPlaneSet_ofReal (hA x hx)).symm

/-- The extension of `F` by its limits is holomorphic on the upper half-plane if `F` is. -/
theorem differentiableOn_extendFrom_upperHalfPlaneSet
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) :
    DifferentiableOn ℂ (extendFrom upperHalfPlaneSet F) upperHalfPlaneSet :=
  hF.congr (extendFrom_extends hF.continuousOn)

/-! ### The discontinuity across the real line -/

/-- If `F` tends to `a`, and takes conjugate values at conjugate points, then `F z - F (conj z)`
tends to `2 i Im a`. -/
theorem tendsto_sub_apply_conj {l : Filter ℂ} {a : ℂ} (h : Tendsto F l (𝓝 a))
    (hconj : ∀ᶠ z in l, F (conj z) = conj (F z)) :
    Tendsto (fun z ↦ F z - F (conj z)) l (𝓝 (2 * I * a.im)) := by
  have hlim := h.sub ((continuous_conj.tendsto _).comp h)
  rw [sub_conj, ofReal_mul, ofReal_ofNat, mul_right_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [hconj] with z hz
  rw [hz, Function.comp_apply]

/-! ### Uniqueness -/

/-- **Boundary uniqueness.** A function holomorphic on the upper half-plane that tends to zero at
every real point near `x₀` vanishes. -/
theorem eqOn_zero_upperHalfPlaneSet_of_tendsto (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    {x₀ : ℝ} (h : ∀ᶠ x : ℝ in 𝓝 x₀, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 0)) :
    EqOn F 0 upperHalfPlaneSet := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  set Ω : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ Metric.ball x₀ r}
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hzero := TauCeti.eqOn_zero_of_zero_on_real_axis
    (f := extendFrom upperHalfPlaneSet F) (Ω := Ω) (x := x₀)
    (TauCeti.isOpen_setOf_im_ne_zero_or_re_mem Metric.isOpen_ball)
    (((convex_ball x₀ r).starConvex_setOf_im_ne_zero_or_re_mem hx₀).isPathConnected
      (Or.inr (by simpa using hx₀))).isConnected.isPreconnected
    (fun z hz ↦ by simpa [Ω] using hz) (Or.inr (by simpa using hx₀))
    (continuousOn_extendFrom_upperHalfPlaneSet (A := 0) hF.continuousOn
      (fun z (hz : z ∈ Ω ∩ {z | 0 ≤ z.im}) ↦ hz.2) fun x hx ↦ hball x (by simpa [Ω] using hx.1))
    ((differentiableOn_extendFrom_upperHalfPlaneSet hF).mono
      fun z (hz : z ∈ Ω ∩ {z | 0 < z.im}) ↦ hz.2)
    fun z hz him ↦ by
      have hre : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      exact hre ▸ extendFrom_upperHalfPlaneSet_ofReal (hball z.re (by simpa [Ω, him] using hz))
  intro z hz
  rw [← extendFrom_extends hF.continuousOn z hz]
  exact hzero ⟨Or.inl (ne_of_gt hz), le_of_lt (α := ℝ) hz⟩

/-- Two functions holomorphic on the upper half-plane whose difference tends to zero at every real
point near `x₀` are equal there. In particular their boundary values near one real point determine
them. -/
theorem eqOn_upperHalfPlaneSet_of_tendsto_sub (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ G upperHalfPlaneSet) {x₀ : ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝 x₀, Tendsto (F - G) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 0)) :
    EqOn F G upperHalfPlaneSet := fun _ hz ↦
  sub_eq_zero.mp (eqOn_zero_upperHalfPlaneSet_of_tendsto (hF.sub hG) h hz)

/-! ### Cauchy's formula on a box standing on the real line -/

/-- The integral of `F z / (z - w)` over the three sides of the box `[a, b] × [0, h]` that lie in
the upper half-plane, traversed from `a` over `a + ih` and `b + ih` to `b`. -/
noncomputable def upperBoxIntegral (F : ℂ → ℂ) (a b h : ℝ) (w : ℂ) : ℂ :=
  I * (∫ y in 0..h, F (a + y * I) / (a + y * I - w)) +
    (∫ x in a..b, F (x + h * I) / (x + h * I - w)) -
    I * ∫ y in 0..h, F (b + y * I) / (b + y * I - w)

theorem upperBoxIntegral_def (F : ℂ → ℂ) (a b h : ℝ) (w : ℂ) :
    upperBoxIntegral F a b h w =
      I * (∫ y in 0..h, F (a + y * I) / (a + y * I - w)) +
        (∫ x in a..b, F (x + h * I) / (x + h * I - w)) -
        I * ∫ y in 0..h, F (b + y * I) / (b + y * I - w) := (rfl)

/-- The integral over the three sides is homogeneous in the function. -/
theorem upperBoxIntegral_const_mul (c : ℂ) (F : ℂ → ℂ) (a b h : ℝ) (w : ℂ) :
    upperBoxIntegral (fun z ↦ c * F z) a b h w = c * upperBoxIntegral F a b h w := by
  simp only [upperBoxIntegral_def, mul_div_assoc, intervalIntegral.integral_const_mul]
  ring

variable {a b h : ℝ} {w : ℂ}

/-- The integral over the three sides depends only on the values in the upper half-plane. -/
theorem upperBoxIntegral_congr (hFG : EqOn F G upperHalfPlaneSet) (hh : 0 < h) :
    upperBoxIntegral F a b h w = upperBoxIntegral G a b h w := by
  have hside (c : ℝ) : ∫ y in 0..h, F (c + y * I) / (c + y * I - w) =
      ∫ y in 0..h, G (c + y * I) / (c + y * I - w) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hh.le] at hy
    have hmem : (c + y * I : ℂ) ∈ upperHalfPlaneSet := by simpa using hy.1
    rw [hFG hmem]
  have htop : ∫ x in a..b, F (x + h * I) / (x + h * I - w) =
      ∫ x in a..b, G (x + h * I) / (x + h * I - w) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      have hmem : (x + h * I : ℂ) ∈ upperHalfPlaneSet := by simpa using hh
      simp only [hFG hmem]
  rw [upperBoxIntegral_def, upperBoxIntegral_def, hside, hside, htop]

/-- The integrand of `upperBoxIntegral` on a vertical side standing on the real point `c` is
integrable if `F` has a limit at `c` and `w` does not lie on the side. -/
theorem intervalIntegrable_div_sub_vertical (hF : ContinuousOn F upperHalfPlaneSet) {c : ℝ} {l : ℂ}
    (hc : Tendsto F (𝓝[upperHalfPlaneSet] (c : ℂ)) (𝓝 l)) (hh : 0 ≤ h)
    (hw : w.re ≠ c ∨ w.im ∉ Icc 0 h) :
    IntervalIntegrable (fun y : ℝ ↦ F (c + y * I) / (c + y * I - w)) volume 0 h := by
  have hE : ContinuousOn (extendFrom upperHalfPlaneSet F) ({c} ×ℂ Icc 0 h) :=
    continuousOn_extendFrom_upperHalfPlaneSet (A := fun _ ↦ l) hF
      (fun _ hz ↦ (mem_reProdIm.mp hz).2.1) fun x hx ↦ by
        obtain rfl : x = c := by simpa using (mem_reProdIm.mp hx).1
        exact hc
  have hcomp : ContinuousOn (fun y : ℝ ↦ extendFrom upperHalfPlaneSet F (c + y * I)) (Icc 0 h) :=
    hE.comp (f := fun y : ℝ ↦ (c + y * I : ℂ)) (by fun_prop)
      fun y hy ↦ mem_reProdIm.mpr (by simpa using hy)
  refine ((hcomp.div (g := fun y : ℝ ↦ (c + y * I - w : ℂ)) (by fun_prop)
    fun y hy h0 ↦ ?_).intervalIntegrable_of_Icc hh).congr fun y hy ↦ ?_
  · obtain rfl := sub_eq_zero.mp h0
    simp_all
  · rw [uIoc_of_le hh] at hy
    have hmem : (c + y * I : ℂ) ∈ upperHalfPlaneSet := by simpa using hy.1
    simp only [Pi.div_apply, extendFrom_extends hF _ hmem]

/-- The integrand of `upperBoxIntegral` on the horizontal side at height `h > 0` is integrable if
`w` does not lie on the side. -/
theorem intervalIntegrable_div_sub_horizontal (hF : ContinuousOn F upperHalfPlaneSet) (hh : 0 < h)
    (hw : w.im ≠ h ∨ w.re ∉ uIcc a b) :
    IntervalIntegrable (fun x : ℝ ↦ F (x + h * I) / (x + h * I - w)) volume a b := by
  have hcomp : ContinuousOn (fun x : ℝ ↦ F (x + h * I)) (uIcc a b) :=
    hF.comp (f := fun x : ℝ ↦ (x + h * I : ℂ)) (by fun_prop) fun x _ ↦ by simpa using hh
  refine (hcomp.div (by fun_prop) fun x hx h0 ↦ ?_).intervalIntegrable
  obtain rfl := sub_eq_zero.mp h0
  simp_all

section Linearity

variable
  (hFa : IntervalIntegrable (fun y : ℝ ↦ F (a + y * I) / (a + y * I - w)) volume 0 h)
  (hFh : IntervalIntegrable (fun x : ℝ ↦ F (x + h * I) / (x + h * I - w)) volume a b)
  (hFb : IntervalIntegrable (fun y : ℝ ↦ F (b + y * I) / (b + y * I - w)) volume 0 h)
  (hGa : IntervalIntegrable (fun y : ℝ ↦ G (a + y * I) / (a + y * I - w)) volume 0 h)
  (hGh : IntervalIntegrable (fun x : ℝ ↦ G (x + h * I) / (x + h * I - w)) volume a b)
  (hGb : IntervalIntegrable (fun y : ℝ ↦ G (b + y * I) / (b + y * I - w)) volume 0 h)

include hFa hFh hFb hGa hGh hGb

/-- The integral over the three sides is additive, for integrands integrable on each side, as given
by `intervalIntegrable_div_sub_vertical` and `intervalIntegrable_div_sub_horizontal`. -/
theorem upperBoxIntegral_add :
    upperBoxIntegral (F + G) a b h w = upperBoxIntegral F a b h w + upperBoxIntegral G a b h w := by
  simp only [upperBoxIntegral_def, Pi.add_apply, add_div, intervalIntegral.integral_add hFa hGa,
    intervalIntegral.integral_add hFh hGh, intervalIntegral.integral_add hFb hGb]
  ring

/-- The integral over the three sides of a difference, for integrands integrable on each side. -/
theorem upperBoxIntegral_sub :
    upperBoxIntegral (F - G) a b h w = upperBoxIntegral F a b h w - upperBoxIntegral G a b h w := by
  simp only [upperBoxIntegral_def, Pi.sub_apply, sub_div, intervalIntegral.integral_sub hFa hGa,
    intervalIntegral.integral_sub hFh hGh, intervalIntegral.integral_sub hFb hGb]
  ring

end Linearity

private theorem continuousOn_extendFrom_box (hF : ContinuousOn F upperHalfPlaneSet)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x))) :
    ContinuousOn (extendFrom upperHalfPlaneSet F) (Icc a b ×ℂ Icc 0 h) :=
  continuousOn_extendFrom_upperHalfPlaneSet hF (fun _ hz ↦ (mem_reProdIm.mp hz).2.1)
    fun x hx ↦ hA x (by simpa using (mem_reProdIm.mp hx).1)

private theorem openBox_subset_upperHalfPlaneSet :
    Ioo a b ×ℂ Ioo 0 h ⊆ upperHalfPlaneSet := fun _ hz ↦ (mem_reProdIm.mp hz).2.1

/-- The bottom side of the box minus the other three, for the extension of `F` by its boundary
values. -/
private theorem boundary_extendFrom_eq (hF : ContinuousOn F upperHalfPlaneSet) (hab : a ≤ b)
    (hh : 0 < h)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x))) :
    let g : ℂ → ℂ := fun z ↦ extendFrom upperHalfPlaneSet F z / (z - w)
    (∫ x : ℝ in a..b, g (x + (0 : ℝ) * I)) - (∫ x : ℝ in a..b, g (x + h * I)) +
        I * (∫ y : ℝ in (0 : ℝ)..h, g (b + y * I)) - I * (∫ y : ℝ in (0 : ℝ)..h, g (a + y * I)) =
      (∫ x in a..b, A x / (x - w)) - upperBoxIntegral F a b h w := by
  intro g
  have hbottom : ∫ x : ℝ in a..b, g (x + (0 : ℝ) * I) = ∫ x in a..b, A x / (x - w) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    simp only [g, ofReal_zero, zero_mul, add_zero, extendFrom_upperHalfPlaneSet_ofReal (hA x hx)]
  rw [hbottom, ← upperBoxIntegral_congr (extendFrom_extends hF) hh, upperBoxIntegral_def]
  ring

/-- **Cauchy's formula with boundary values.** For `w` inside the box `[a, b] × [0, h]`, the
integral over the bottom side of the boundary value divided by `x - w` is `2πi F w` plus the
integral over the other three sides. -/
theorem integral_div_sub_eq_add_upperBoxIntegral (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo 0 h) :
    ∫ x in a..b, A x / (x - w) = 2 * Real.pi * I * F w + upperBoxIntegral F a b h w := by
  have hab : a ≤ b := (hre.1.trans hre.2).le
  have hh : 0 < h := him.1.trans him.2
  have hw : w ∈ Ioo a b ×ℂ Ioo 0 h := mem_reProdIm.mpr ⟨hre, him⟩
  have hE := differentiableOn_extendFrom_upperHalfPlaneSet hF
  have hres : TauCeti.Contour.residue (fun z ↦ extendFrom upperHalfPlaneSet F z / (z - w)) w =
      F w := by
    have := TauCeti.Contour.residue_div_sub_pow_of_analyticAt
      (hE.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds him.1)) 0
    simpa [extendFrom_extends hF.continuousOn w him.1] using this
  have hrect := TauCeti.Contour.rectangle_boundary_integral_eq_residues
    (f := fun z ↦ extendFrom upperHalfPlaneSet F z / (z - w)) (P := {w}) hab hh.le
    (by simpa using hw)
    (((continuousOn_extendFrom_box hF.continuousOn hA).mono sdiff_subset).div (by fun_prop)
      fun z hz ↦ sub_ne_zero.mpr (by simpa using hz.2))
    ((hE.mono (sdiff_subset.trans openBox_subset_upperHalfPlaneSet)).div (by fun_prop)
      fun z hz ↦ sub_ne_zero.mpr (by simpa using hz.2))
  rw [boundary_extendFrom_eq hF.continuousOn hab hh hA, Finset.sum_singleton, hres] at hrect
  linear_combination hrect

/-- For `w` in the open lower half-plane, which is outside the box `[a, b] × [0, h]`, the integral
over the bottom side of the boundary value divided by `x - w` equals the integral over the other
three sides. -/
theorem integral_div_sub_eq_upperBoxIntegral (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hab : a ≤ b) (hh : 0 < h)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (hw : w.im < 0) :
    ∫ x in a..b, A x / (x - w) = upperBoxIntegral F a b h w := by
  have hne {z : ℂ} (hz : 0 ≤ z.im) : z - w ≠ 0 := by
    rintro h0
    rw [sub_eq_zero] at h0
    exact absurd (h0 ▸ hz) hw.not_ge
  have hrect := TauCeti.Contour.rectangle_boundary_integral_eq_residues
    (f := fun z ↦ extendFrom upperHalfPlaneSet F z / (z - w)) (P := ∅) hab hh.le (by simp)
    (((continuousOn_extendFrom_box hF.continuousOn hA).div (by fun_prop)
      fun z hz ↦ hne (mem_reProdIm.mp hz).2.1).mono sdiff_subset)
    (((differentiableOn_extendFrom_upperHalfPlaneSet hF).div (by fun_prop)
      fun z hz ↦ hne (LT.lt.le hz)).mono (sdiff_subset.trans openBox_subset_upperHalfPlaneSet))
  rw [boundary_extendFrom_eq hF.continuousOn hab hh hA, Finset.sum_empty, mul_zero] at hrect
  exact sub_eq_zero.mp hrect

/-- The integral of the conjugate boundary value is the conjugate of the integral at the conjugate
point, and so is given by the three other sides alone. -/
private theorem integral_conj_div_sub_eq (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo 0 h) :
    ∫ x in a..b, conj (A x) / (x - w) = conj (upperBoxIntegral F a b h (conj w)) := by
  rw [← integral_div_sub_eq_upperBoxIntegral hF (hre.1.trans hre.2).le (him.1.trans him.2) hA
    (by simpa using him.1), ← intervalIntegral.intervalIntegral_conj]
  simp

/-- **Finite-contour dispersion relation.** Inside the box `[a, b] × [0, h]`, a function holomorphic
on the upper half-plane is given by the imaginary part of its boundary value on `[a, b]` and its
values on the three sides of the box in the half-plane. -/
theorem eq_integral_im_div_sub_sub_upperBoxIntegral (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo 0 h) :
    F w = (Real.pi : ℂ)⁻¹ * (∫ x in a..b, ((A x).im : ℂ) / (x - w)) -
      (2 * Real.pi * I)⁻¹ *
        (upperBoxIntegral F a b h w - conj (upperBoxIntegral F a b h (conj w))) := by
  have hAc : ContinuousOn A (uIcc a b) := by
    rw [uIcc_of_le (hre.1.trans hre.2).le]
    exact continuousOn_of_tendsto_upperHalfPlaneSet hF.continuousOn hA
  have hint := hAc.intervalIntegrable_div_ofReal_sub (μ := volume) him.1.ne'
  have hconj := ContinuousOn.intervalIntegrable_div_ofReal_sub (f := fun x ↦ conj (A x))
    (μ := volume) (continuous_conj.comp_continuousOn hAc) him.1.ne'
  have hsub : 2 * I * (∫ x in a..b, ((A x).im : ℂ) / (x - w)) =
      (∫ x in a..b, A x / (x - w)) - ∫ x in a..b, conj (A x) / (x - w) := by
    rw [← intervalIntegral.integral_sub hint hconj, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [← sub_div, sub_conj]
    push_cast
    ring
  rw [integral_div_sub_eq_add_upperBoxIntegral hF hA hre him,
    integral_conj_div_sub_eq hF hA hre him] at hsub
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination -hsub

/-- **Finite-contour dispersion relation**, for the real part: inside the box `[a, b] × [0, h]`, a
function holomorphic on the upper half-plane is given by the real part of its boundary value on
`[a, b]` and its values on the three sides of the box in the half-plane. -/
theorem eq_integral_re_div_sub_sub_upperBoxIntegral (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x ∈ Icc a b, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo 0 h) :
    F w = (Real.pi * I : ℂ)⁻¹ * (∫ x in a..b, ((A x).re : ℂ) / (x - w)) -
      (2 * Real.pi * I)⁻¹ *
        (upperBoxIntegral F a b h w + conj (upperBoxIntegral F a b h (conj w))) := by
  -- apply the previous statement to `I * F`, whose boundary value has imaginary part `re A`
  have key := eq_integral_im_div_sub_sub_upperBoxIntegral (F := fun z ↦ I * F z)
    (A := fun x ↦ I * A x) (hF.const_mul I) (fun x hx ↦ (hA x hx).const_mul I) hre him
  simp only [upperBoxIntegral_const_mul, I_mul_im, map_mul, conj_I] at key
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at key ⊢
  linear_combination key

end EpsilonEridani
