/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.SlitPlaneExtensions
public import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.BoundaryValue
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Measure.Support
import EpsilonEridani.Mathematics.Analysis.Asymptotics.Cocompact
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Dispersion relations on the upper half-plane

Let `F` be holomorphic on the open upper half-plane, with a boundary value `A x` at every real point
`x`. On a box `[-R, R] × [0, R]`, Cauchy's formula expresses `F w` through the imaginary part of `A`
on `[-R, R]` and the integrals `upperBoxIntegral F (-R) R R` over the other three sides, taken at
`w` and at `conj w`. If `F` vanishes at infinity in the half-plane, both of these tend to zero as
`R → ∞`, and only the integral over the real line is left:

  `F w = π⁻¹ ∫ Im A x / (x - w) dx`.

A function that does not vanish at infinity is treated by dividing it by a polynomial first, which
gives a subtracted dispersion relation. One subtraction at `a` replaces `F` by
`dslope F a z = (F z - F a) / (z - a)`.

## Main results

* `tendsto_upperBoxIntegral_zero`: the integral over the three other sides tends to zero.
* `tendsto_integral_im_div_sub`: the dispersion relation, with the integral over the real line as
  the limit of the integrals over `[-R, R]`.
* `eq_integral_im_div_sub`: the dispersion relation for an integrable integrand.
* `tendsto_dslope_cobounded`: if `F z / z` has a limit at infinity, then `dslope F a` has the same
  limit.
* `integrable_ofReal_mul_div_sub` and `continuousAt_integral_ofReal_mul_div_sub`: integrability of
  `x g(x) / (x - w)` for `w` off the support of the measure, and continuity of its integral in `w`.
  For a measure on a cut `(c, ∞)` this covers every `w` outside the cut
  (`notMem_image_support_restrict_Ioi`).

## References

* E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Oxford University
  Press (1948), ch. V.
* H. M. Nussenzveig, *Causality and Dispersion Relations*, Academic Press (1972), ch. 1.
-/

public section

namespace EpsilonEridani

open Bornology Complex ComplexConjugate Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

variable {F : ℂ → ℂ} {A : ℝ → ℂ} {w : ℂ} {c : ℝ}

/-- **The other sides of a large box do not contribute.** If `F` vanishes at infinity in the upper
half-plane, its Cauchy integral over the three sides in the half-plane of the box
`[-R, R] × [0, R]` tends to zero as `R → ∞`. -/
theorem tendsto_upperBoxIntegral_zero
    (hF : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) (w : ℂ) :
    Tendsto (fun R : ℝ ↦ upperBoxIntegral F (-R) R R w) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, -, hρ⟩ := ((hasBasis_cobounded_norm.inf_principal _).eventually_iff).mp
    (hF.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 16 by positivity)))
  filter_upwards [eventually_ge_atTop ρ, eventually_ge_atTop (2 * ‖w‖), eventually_gt_atTop 0]
    with R hR hRw hR0
  -- on the three sides `‖z‖ ≥ R`, so the integrand is at most `ε / (8 R)`
  have key : ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → ‖F z / (z - w)‖ ≤ ε / (8 * R) := fun z hz hRz ↦ by
    have hFz : ‖F z‖ < ε / 16 := by simpa using hρ ⟨hR.trans hRz, hz⟩
    have hzw : R / 2 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
    calc ‖F z / (z - w)‖ = ‖F z‖ / ‖z - w‖ := norm_div _ _
      _ ≤ ε / 16 / (R / 2) := by gcongr
      _ = ε / (8 * R) := by field_simp; norm_num
  have hside : ∀ c : ℝ, |c| = R →
      ‖∫ y in 0..R, F (c + y * I) / (c + y * I - w)‖ ≤ ε / 8 := fun c hc ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (8 * R))
      fun y hy ↦ key _ ?_ ?_).trans_eq ?_
    · rw [uIoc_of_le hR0.le] at hy
      simpa using hy.1
    · simpa [hc] using abs_re_le_norm (c + y * I : ℂ)
    · rw [sub_zero, abs_of_pos hR0]
      field_simp
  have htop : ‖∫ x in (-R)..R, F (x + R * I) / (x + R * I - w)‖ ≤ ε / 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (8 * R))
      fun x _ ↦ key _ (by simpa using hR0) ?_).trans_eq ?_
    · simpa [abs_of_pos hR0] using abs_im_le_norm (x + R * I : ℂ)
    · rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      field_simp
      norm_num
  have hl := hside (-R) (by rw [abs_neg, abs_of_pos hR0])
  have hr := hside R (abs_of_pos hR0)
  rw [dist_zero_right, upperBoxIntegral_def]
  calc _ ≤ ‖I * ∫ y in 0..R, F ((-R : ℝ) + y * I) / ((-R : ℝ) + y * I - w)‖ +
        ‖∫ x in (-R)..R, F (x + R * I) / (x + R * I - w)‖ +
        ‖I * ∫ y in 0..R, F (R + y * I) / (R + y * I - w)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by
      rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
      linarith

/-- **Dispersion relation**, as a limit of finite integrals. A function `F`, holomorphic on the
upper half-plane and vanishing at infinity there, with boundary value `A x` at every real point `x`,
is the limit of the Cauchy integrals of `π⁻¹ Im A` over `[-R, R]`. The limit exists without any
integrability assumption on `Im A`. -/
theorem tendsto_integral_im_div_sub (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x : ℝ, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (h0 : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) (hw : 0 < w.im) :
    Tendsto (fun R : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ x in (-R)..R, ((A x).im : ℂ) / (x - w)) atTop
      (𝓝 (F w)) := by
  have hbox := ((tendsto_upperBoxIntegral_zero h0 w).sub
    ((continuous_conj.tendsto _).comp (tendsto_upperBoxIntegral_zero h0 (conj w)))).const_mul
      (2 * Real.pi * I)⁻¹
  rw [map_zero, sub_zero, mul_zero] at hbox
  have hsum := hbox.const_add (F w)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop |w.re|, eventually_gt_atTop w.im] with R hre him
  have := eq_integral_im_div_sub_sub_upperBoxIntegral (h := R) hF (fun x _ ↦ hA x)
    (abs_lt.mp hre) ⟨hw, him⟩
  simp only [Function.comp_apply]
  linear_combination this

/-- **Unsubtracted dispersion relation.** A function holomorphic on the upper half-plane and
vanishing at infinity there is the Cauchy integral of `π⁻¹` times the imaginary part of its boundary
value, when that integral converges absolutely. -/
theorem eq_integral_im_div_sub (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x : ℝ, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (h0 : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) (hw : 0 < w.im)
    (hint : Integrable fun x : ℝ ↦ ((A x).im : ℂ) / (x - w)) :
    F w = (Real.pi : ℂ)⁻¹ * ∫ x : ℝ, ((A x).im : ℂ) / (x - w) :=
  tendsto_nhds_unique (tendsto_integral_im_div_sub hF hA h0 hw)
    ((intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul _)

/-- **One subtraction.** If `F z / z` tends to `b` at infinity, then so does the difference quotient
`(F z - F a) / (z - a)`. For `b = 0`, a function that grows more slowly than `z` vanishes at
infinity after one subtraction. -/
theorem tendsto_dslope_cobounded {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {b : ℂ}
    (h : Tendsto (fun z ↦ F z / z) l (𝓝 b)) (a : ℂ) : Tendsto (dslope F a) l (𝓝 b) := by
  have hdiv : ∀ c : ℂ, Tendsto (fun z : ℂ ↦ c / z) l (𝓝 0) := fun c ↦ by
    simpa using (tendsto_const_div_pow_cobounded one_ne_zero c).mono_left hl
  have hlim := (h.sub (hdiv (F a))).div ((hdiv a).const_sub 1) (by simp)
  rw [sub_zero, sub_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hl (eventually_ne_cobounded a), hl (eventually_ne_cobounded 0)] with z hza hz
  rw [Pi.div_apply, dslope_of_ne _ hza, slope_def_field, ← sub_div, one_sub_div hz,
    div_div_div_cancel_right₀ hz]

/-- Near a point `w` off a closed set `S` of real numbers, `|x|` is at most a fixed multiple of
`|x - z|`, uniformly for `x ∈ S`. -/
private theorem exists_norm_ofReal_le_mul_norm_sub {S : Set ℝ} (hS : IsClosed S)
    (hw : w ∉ ((↑) : ℝ → ℂ) '' S) :
    ∃ C ≥ 0, ∀ᶠ z in 𝓝 w, ∀ x ∈ S, ‖(x : ℂ)‖ ≤ C * ‖(x - z : ℂ)‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isometry_ofReal.isClosedEmbedding.isClosedMap S hS).isOpen_compl w hw
  refine ⟨1 + (‖w‖ + δ) / (δ / 2), by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds w (half_pos hδ)] with z hz x hx
  have hzw : ‖z - w‖ < δ / 2 := by rwa [← dist_eq_norm]
  have hxw : δ ≤ ‖(x - w : ℂ)‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp fun h ↦ hball h (mem_image_of_mem _ hx)
  have hxz : δ / 2 ≤ ‖(x - z : ℂ)‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub (x : ℂ) z w]
  have hz' : ‖z‖ ≤ ‖w‖ + δ := by linarith [norm_le_norm_add_norm_sub' z w]
  calc ‖(x : ℂ)‖ ≤ ‖(x - z : ℂ)‖ + ‖z‖ := by simpa using norm_add_le (x - z : ℂ) z
    _ ≤ ‖(x - z : ℂ)‖ + (‖w‖ + δ) / (δ / 2) * (δ / 2) := by
        rw [div_mul_cancel₀ _ (half_pos hδ).ne']
        gcongr
    _ ≤ (1 + (‖w‖ + δ) / (δ / 2)) * ‖(x - z : ℂ)‖ := by
        rw [add_mul, one_mul]
        gcongr

/-- The bound on the integrand `x g(x) / (x - z)`. It holds for `z = x` as well, where the quotient
is zero. -/
private theorem norm_ofReal_mul_div_sub_le {g : ℝ → ℂ} {C x : ℝ} {z : ℂ} (hC : 0 ≤ C)
    (hle : ‖(x : ℂ)‖ ≤ C * ‖(x - z : ℂ)‖) : ‖x * g x / (x - z)‖ ≤ C * ‖g x‖ := by
  rw [norm_div, norm_mul]
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
  rw [mul_right_comm]
  gcongr

private theorem aestronglyMeasurable_ofReal_mul_div_sub {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g μ) (z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ x * g x / (x - z)) μ :=
  (hg.mul (by fun_prop : Measurable fun x : ℝ ↦ (x / (x - z) : ℂ)).aestronglyMeasurable).congr
    (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)

/-- The Cauchy kernel at a point off the support of the measure gains one power of `x`: if `g` is
integrable, then so is `x g(x) / (x - w)`. This includes every `w` off the real line, and the real
points in the gaps of the support. -/
theorem integrable_ofReal_mul_div_sub {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ)
    (hw : w ∉ ((↑) : ℝ → ℂ) '' μ.support) : Integrable (fun x : ℝ ↦ x * g x / (x - w)) μ := by
  obtain ⟨C, hC, hle⟩ := exists_norm_ofReal_le_mul_norm_sub Measure.isClosed_support hw
  refine Integrable.mono' (hg.norm.const_mul C)
    (aestronglyMeasurable_ofReal_mul_div_sub hg.aestronglyMeasurable w) ?_
  filter_upwards [Measure.support_mem_ae] with x hx
  exact norm_ofReal_mul_div_sub_le hC (hle.self_of_nhds x hx)

/-- For integrable `g`, the integral of `x g(x) / (x - w)` is continuous in `w` off the support of
the measure. -/
theorem continuousAt_integral_ofReal_mul_div_sub {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ)
    (hw : w ∉ ((↑) : ℝ → ℂ) '' μ.support) :
    ContinuousAt (fun z : ℂ ↦ ∫ x, x * g x / (x - z) ∂μ) w := by
  obtain ⟨C, hC, hle⟩ := exists_norm_ofReal_le_mul_norm_sub Measure.isClosed_support hw
  refine continuousAt_of_dominated (.of_forall fun z ↦
    aestronglyMeasurable_ofReal_mul_div_sub hg.aestronglyMeasurable z) ?_
    (hg.norm.const_mul C) ?_
  · filter_upwards [hle] with z hz
    filter_upwards [Measure.support_mem_ae] with x hx
    exact norm_ofReal_mul_div_sub_le hC (hz x hx)
  · filter_upwards [Measure.support_mem_ae] with x hx
    exact continuousAt_const.div (by fun_prop)
      (sub_ne_zero.mpr fun h ↦ hw (h ▸ mem_image_of_mem _ hx))

/-- A point outside the cut `[c, ∞)` lies off the support of every measure restricted to
`(c, ∞)`. -/
theorem notMem_image_support_restrict_Ioi (μ : Measure ℝ) (hw : w ∈ rightCutPlane c) :
    w ∉ ((↑) : ℝ → ℂ) '' (μ.restrict (Ioi c)).support := by
  rintro ⟨x, hx, rfl⟩
  have hx' := (Measure.support_restrict_subset hx).1
  rw [closure_Ioi] at hx'
  exact (ofReal_mem_rightCutPlane.mp hw).not_ge hx'

end EpsilonEridani
