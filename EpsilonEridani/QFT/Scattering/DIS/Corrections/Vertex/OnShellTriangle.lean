/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The infrared logarithm of a scalar triangle with on-shell charged legs

The scalar one-loop triangle in which a photon of mass `lam` is exchanged between two on-shell
charged legs of momenta `p` and `q` has the Feynman-parameter denominator
`(x p + y q)² + lam² (1 - x - y)` on the simplex `x, y ≥ 0`, `x + y ≤ 1`. In the square
coordinates `s = x + y`, `t = y / (x + y)`, with Jacobian `s`, it is
`A(t) s² + lam² (1 - s)`, where `A(t) = ((1 - t) p + t q)²` is the squared mass of the
interpolated momentum. The dependence on the external momenta is entirely in `A`.

This file studies the integral for an arbitrary profile `A`, continuous and positive on `[0, 1]`.
As the photon mass is removed it equals `log (1 / lam)` times `∫ dt / A(t)`, plus the finite part
`∫ dt log A(t) / (2 A(t))`, plus a remainder tending to zero. Equal lepton masses and two
arbitrary timelike momenta in a common time cone are both instances.

## Main definitions

* `onShellTriangleIntegral A lam`: the triangle integral at photon mass `lam`.
* `onShellTriangleLogCoefficient A`: the coefficient of `log (1 / lam)`.
* `onShellTriangleFinitePart A`: the finite part.

## Main statements

* `tendsto_onShellTriangleIntegral_sub_log`: the infrared asymptotics.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, §§6.3–6.5.
* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. **13** (1961) 379.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- The scalar triangle with a photon of mass `lam` between two on-shell legs, in square Feynman
coordinates. `A t` is the squared mass of the external momentum interpolated at the ratio `t` of
the two charged-leg parameters. The loop normalisation and numerators are stripped off. -/
def onShellTriangleIntegral (A : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, s / (A t * s ^ 2 + lam ^ 2 * (1 - s))

lemma onShellTriangleIntegral_def (A : ℝ → ℝ) (lam : ℝ) : onShellTriangleIntegral A lam =
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, s / (A t * s ^ 2 + lam ^ 2 * (1 - s)) := (rfl)

/-- The coefficient of `log (1 / lam)` in the on-shell triangle. -/
def onShellTriangleLogCoefficient (A : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (A t)⁻¹

lemma onShellTriangleLogCoefficient_def (A : ℝ → ℝ) :
    onShellTriangleLogCoefficient A = ∫ t in (0 : ℝ)..1, (A t)⁻¹ := (rfl)

/-- The finite part of the on-shell triangle after subtracting the logarithm of the photon mass,
in the mass units used for `lam`. -/
def onShellTriangleFinitePart (A : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log (A t) / (2 * A t)

lemma onShellTriangleFinitePart_def (A : ℝ → ℝ) :
    onShellTriangleFinitePart A = ∫ t in (0 : ℝ)..1, Real.log (A t) / (2 * A t) := (rfl)

/-! ### Exchange of the legs and constant profiles -/

/-- Exchanging the two charged legs, `t ↦ 1 - t`, preserves the triangle. -/
lemma onShellTriangleIntegral_comp_one_sub (A : ℝ → ℝ) (lam : ℝ) :
    onShellTriangleIntegral (fun t => A (1 - t)) lam = onShellTriangleIntegral A lam := by
  rw [onShellTriangleIntegral_def, onShellTriangleIntegral_def]
  simpa only [sub_self, sub_zero] using
    integral_comp_sub_left (a := 0) (b := 1)
      (fun t => ∫ s in (0 : ℝ)..1, s / (A t * s ^ 2 + lam ^ 2 * (1 - s))) 1

/-- Exchanging the two charged legs preserves the coefficient of the infrared logarithm. -/
lemma onShellTriangleLogCoefficient_comp_one_sub (A : ℝ → ℝ) :
    onShellTriangleLogCoefficient (fun t => A (1 - t)) = onShellTriangleLogCoefficient A := by
  rw [onShellTriangleLogCoefficient_def, onShellTriangleLogCoefficient_def]
  simpa only [sub_self, sub_zero] using
    integral_comp_sub_left (a := 0) (b := 1) (fun t => (A t)⁻¹) 1

/-- Exchanging the two charged legs preserves the finite part. -/
lemma onShellTriangleFinitePart_comp_one_sub (A : ℝ → ℝ) :
    onShellTriangleFinitePart (fun t => A (1 - t)) = onShellTriangleFinitePart A := by
  rw [onShellTriangleFinitePart_def, onShellTriangleFinitePart_def]
  simpa only [sub_self, sub_zero] using
    integral_comp_sub_left (a := 0) (b := 1) (fun t => Real.log (A t) / (2 * A t)) 1

/-- For a constant profile `a`, as for coinciding legs of squared mass `a`, the logarithmic
coefficient is `a⁻¹`. -/
@[simp] lemma onShellTriangleLogCoefficient_const (a : ℝ) :
    onShellTriangleLogCoefficient (fun _ => a) = a⁻¹ := by
  simp [onShellTriangleLogCoefficient_def]

/-- The finite part for a constant profile. -/
@[simp] lemma onShellTriangleFinitePart_const (a : ℝ) :
    onShellTriangleFinitePart (fun _ => a) = Real.log a / (2 * a) := by
  simp [onShellTriangleFinitePart_def]

/-! ### Removing the photon mass -/

/-- At a nonzero photon mass the triangle denominator is positive for every `s ∈ [0, 1]`,
including the infrared endpoint `s = 0`. -/
lemma onShellTriangleDenominator_pos {a lam s : ℝ} (ha : 0 < a) (hlam : lam ≠ 0)
    (hs : s ∈ Icc 0 1) : 0 < a * s ^ 2 + lam ^ 2 * (1 - s) := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, sq_pos_of_ne_zero hlam]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_pos h))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs.2))

private def radialRemainderIntegrand (a lam s : ℝ) : ℝ :=
  lam ^ 2 / (2 * a * (a * s ^ 2 + lam ^ 2 * (1 - s)))

private def radialRemainder (a lam : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, radialRemainderIntegrand a lam s

private lemma radialIntegral_eq {a lam : ℝ} (ha : 0 < a) (hlam : lam ≠ 0) :
    (∫ s in (0 : ℝ)..1, s / (a * s ^ 2 + lam ^ 2 * (1 - s))) =
      Real.log (a / lam ^ 2) / (2 * a) + radialRemainder a lam := by
  let D : ℝ → ℝ := fun s => a * s ^ 2 + lam ^ 2 * (1 - s)
  have hD (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : 0 < D s :=
    onShellTriangleDenominator_pos ha hlam (by simpa only [uIcc_of_le zero_le_one] using hs)
  have hDeriv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => Real.log (D s) / (2 * a))
        ((2 * a * s - lam ^ 2) / (2 * a * D s)) s := by
    have hd : HasDerivAt D (2 * a * s - lam ^ 2) s := by
      dsimp only [D]
      convert (((hasDerivAt_id s).pow 2).const_mul a).add
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (lam ^ 2)) using 1
      · rfl
      · simp only [id, mul_one]
        ring
    convert (hd.log (hD s hs).ne').div_const (2 * a) using 1
    rw [div_div, mul_comm (D s)]
  have hJ : IntervalIntegrable (fun s => (2 * a * s - lam ^ 2) / (2 * a * D s))
      volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs =>
      mul_ne_zero (by positivity) (hD s hs).ne').intervalIntegrable
  have hR : IntervalIntegrable (radialRemainderIntegrand a lam) volume 0 1 := by
    unfold radialRemainderIntegrand
    exact (ContinuousOn.div continuousOn_const (by fun_prop) fun s hs =>
      mul_ne_zero (by positivity) (hD s hs).ne').intervalIntegrable
  calc
    _ = ∫ s in (0 : ℝ)..1,
        ((2 * a * s - lam ^ 2) / (2 * a * D s) + radialRemainderIntegrand a lam s) := by
      apply integral_congr
      intro s hs
      dsimp only [D, radialRemainderIntegrand]
      field_simp [ha.ne', (hD s hs).ne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hJ hR, integral_eq_sub_of_hasDerivAt hDeriv hJ,
        radialRemainder]
      have hD₁ : D 1 = a := by simp [D]
      have hD₀ : D 0 = lam ^ 2 := by simp [D]
      rw [hD₁, hD₀, Real.log_div ha.ne' (pow_ne_zero _ hlam)]
      ring

private lemma radialRemainderIntegrand_nonneg_le {a lam s : ℝ} (ha : 0 < a)
    (hlam : lam ≠ 0) (hsmall : lam ^ 2 ≤ a) (hs : s ∈ Ioc 0 1) :
    0 ≤ radialRemainderIntegrand a lam s ∧ radialRemainderIntegrand a lam s ≤ 2 / a := by
  unfold radialRemainderIntegrand
  have hd := onShellTriangleDenominator_pos ha hlam (Ioc_subset_Icc_self hs)
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) ha).2 ?_⟩
  suffices lam ^ 2 ≤ 4 * (a * s ^ 2 + lam ^ 2 * (1 - s)) by
    nlinarith [mul_le_mul_of_nonneg_right this ha.le]
  by_cases h : s ≤ 1 / 2
  · nlinarith [mul_nonneg ha.le (sq_nonneg s), mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr h)]
  · have hs' : 1 / 4 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    nlinarith [mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hs' ha.le]

private lemma tendsto_radialRemainder {a : ℝ} (ha : 0 < a) :
    Tendsto (radialRemainder a) (𝓝[>] 0) (𝓝 0) := by
  unfold radialRemainder
  have hsmall : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam ^ 2 ≤ a :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually_le_const (by simpa using ha)
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (l := 𝓝[>] (0 : ℝ))
    (F := fun lam => radialRemainderIntegrand a lam)
    (f := fun _ => (0 : ℝ)) (fun _ => 2 / a)
    (Eventually.of_forall fun _ => by
      unfold radialRemainderIntegrand
      exact (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable)
    ?_ intervalIntegrable_const ?_
  · simpa only [intervalIntegral.integral_zero] using h
  · filter_upwards [hsmall, self_mem_nhdsWithin] with lam hl hlam
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    obtain ⟨h₁, h₂⟩ := radialRemainderIntegrand_nonneg_le ha (ne_of_gt hlam) hl hs
    rwa [Real.norm_of_nonneg h₁]
  · refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hc : ContinuousAt (fun lam => radialRemainderIntegrand a lam s) 0 := by
      unfold radialRemainderIntegrand
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp [ha.ne', hs.1.ne']
    convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) using 1
    simp [radialRemainderIntegrand]

private lemma stronglyMeasurable_radialRemainder (lam : ℝ) :
    StronglyMeasurable fun a => radialRemainder a lam := by
  unfold radialRemainder
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply StronglyMeasurable.integral_prod_right
  unfold radialRemainderIntegrand
  exact (Measurable.div (by fun_prop) (by fun_prop)).stronglyMeasurable

-- The residual radial integral is bounded uniformly in `a ≥ a₀` and in `lam² ≤ a₀`.
private lemma norm_radialRemainder_le {a₀ a lam : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hlam : lam ≠ 0) (hsmall : lam ^ 2 ≤ a₀) : ‖radialRemainder a lam‖ ≤ 2 / a₀ := by
  refine le_trans ?_ (div_le_div_of_nonneg_left zero_le_two ha₀ ha)
  rw [radialRemainder]
  simpa only [sub_zero, abs_one, mul_one] using
    norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 2 / a)
      (f := radialRemainderIntegrand a lam) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        obtain ⟨h₁, h₂⟩ := radialRemainderIntegrand_nonneg_le (ha₀.trans_le ha) hlam
          (hsmall.trans ha) hs
        rwa [Real.norm_of_nonneg h₁]

section Asymptotics

variable {A : ℝ → ℝ}

private lemma aestronglyMeasurable_radialRemainder_comp (hA : ContinuousOn A (Icc 0 1))
    (lam : ℝ) : AEStronglyMeasurable (fun t => radialRemainder (A t) lam)
      (volume.restrict (Ioc 0 1)) :=
  (stronglyMeasurable_radialRemainder lam).aestronglyMeasurable.comp_aemeasurable
    ((hA.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)

private lemma tendsto_integral_radialRemainder_comp (hA : ContinuousOn A (Icc 0 1)) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (hle : ∀ t ∈ Icc (0 : ℝ) 1, a₀ ≤ A t) :
    Tendsto (fun lam => ∫ t in (0 : ℝ)..1, radialRemainder (A t) lam) (𝓝[>] 0) (𝓝 0) := by
  have hsmall : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam ^ 2 ≤ a₀ :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually_le_const (by simpa using ha₀)
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (l := 𝓝[>] (0 : ℝ))
    (F := fun lam t => radialRemainder (A t) lam) (f := fun _ => (0 : ℝ)) (fun _ => 2 / a₀)
    (Eventually.of_forall fun lam => by
      simpa only [uIoc_of_le zero_le_one] using aestronglyMeasurable_radialRemainder_comp hA lam)
    ?_ intervalIntegrable_const ?_
  · simpa only [intervalIntegral.integral_zero] using h
  · filter_upwards [hsmall, self_mem_nhdsWithin] with lam hl hlam
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact norm_radialRemainder_le ha₀ (hle t (Ioc_subset_Icc_self ht)) (ne_of_gt hlam) hl
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact tendsto_radialRemainder (ha₀.trans_le (hle t (Ioc_subset_Icc_self ht)))

/-- **The infrared logarithm of the on-shell triangle.** For a squared-mass profile continuous and
positive on `[0, 1]`, the triangle at photon mass `lam` is
`log (1 / lam) * onShellTriangleLogCoefficient A + onShellTriangleFinitePart A + o(1)` as
`lam → 0⁺`. -/
theorem tendsto_onShellTriangleIntegral_sub_log (hA : ContinuousOn A (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A t) :
    Tendsto (fun lam => onShellTriangleIntegral A lam -
      Real.log lam⁻¹ * onShellTriangleLogCoefficient A) (𝓝[>] 0)
      (𝓝 (onShellTriangleFinitePart A)) := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hA
  have ha₀ := hpos t₀ ht₀
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, A t₀ ≤ A t := fun t ht => hmin ht
  have hlog : IntervalIntegrable (fun t => Real.log (A t) / (2 * A t)) volume 0 1 :=
    ((hA.log fun t ht => (hpos t ht).ne').div (continuousOn_const.mul hA) fun t ht =>
      mul_ne_zero two_ne_zero (hpos t ht).ne').intervalIntegrable_of_Icc zero_le_one
  have hinv : IntervalIntegrable (fun t => (A t)⁻¹) volume 0 1 :=
    (hA.inv₀ fun t ht => (hpos t ht).ne').intervalIntegrable_of_Icc zero_le_one
  have hlim := (tendsto_integral_radialRemainder_comp hA ha₀ hle).const_add
    (onShellTriangleFinitePart A)
  rw [add_zero] at hlim
  have hsmall : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam ^ 2 ≤ A t₀ :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually_le_const (by simpa using ha₀)
  refine hlim.congr' ?_
  filter_upwards [hsmall, self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
  have hR : IntervalIntegrable (fun t => radialRemainder (A t) lam) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const (2 / A t₀)).mono' (aestronglyMeasurable_radialRemainder_comp hA lam) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact norm_radialRemainder_le ha₀ (hle t (Ioc_subset_Icc_self ht)) hlam.ne' hl
  have hEq : onShellTriangleIntegral A lam = ∫ t in (0 : ℝ)..1,
      (Real.log (A t) / (2 * A t) + Real.log lam⁻¹ * (A t)⁻¹) + radialRemainder (A t) lam := by
    refine integral_congr fun t ht => ?_
    have hAt := hpos t (by simpa only [uIcc_of_le zero_le_one] using ht)
    simp only [radialIntegral_eq hAt hlam.ne']
    rw [Real.log_div hAt.ne' (pow_ne_zero _ hlam.ne'), Real.log_pow, Real.log_inv]
    ring
  rw [hEq, intervalIntegral.integral_add (hlog.add (hinv.const_mul _)) hR,
    intervalIntegral.integral_add hlog (hinv.const_mul _), intervalIntegral.integral_const_mul,
    onShellTriangleFinitePart_def, onShellTriangleLogCoefficient_def]
  ring

end Asymptotics

end EpsilonEridani.QFT.Scattering.DIS.Corrections
