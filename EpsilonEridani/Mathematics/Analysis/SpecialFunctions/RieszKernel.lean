/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Beta.LIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The composition formula for Riesz kernels

On a real inner product space `E` of finite dimension `d` the *Riesz kernels* are the powers
`‖z‖ ^ (2 a - d)` of the norm. For `a, b > 0` with `a + b < d / 2` the convolution of two of
them converges away from the origin and is, up to a constant, again one:

```
∫ ‖x - z‖ ^ (2 a - d) ‖z - y‖ ^ (2 b - d) dz = C(a, b) ‖x - y‖ ^ (2 (a + b) - d),
C(a, b) = π ^ (d / 2) Γ(a) Γ(b) Γ(d/2 - a - b) / (Γ(d/2 - a) Γ(d/2 - b) Γ(a + b)),
```

for `x ≠ y`. The three conditions on `a` and `b` are the convergence of the integral at `z = x`, at
`z = y` and at infinity. In perturbation theory this is the massless one-loop bubble integral with
arbitrary powers of the two propagators. In the plane, `d = 2`, it evaluates analytically
regularised integrals of the leading-order dipole kernel of small-`x` evolution.

## Main statements

* `EpsilonEridani.integrable_norm_sub_rpow_mul_norm_sub_rpow`: the convolution integral converges.
* `EpsilonEridani.integral_norm_sub_rpow_mul_norm_sub_rpow`: its value.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press 1970, ch. V, §1.
-/

public section

open MeasureTheory Module ProbabilityTheory Real Set

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Euler's integral `∫₀^∞ t ^ (α - 1) e ^ (- r t) dt = Γ(α) r ^ (-α)`, as a lower integral. -/
private lemma lintegral_rpow_mul_exp_neg_mul {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (α - 1) * exp (-(r * t))) =
      ENNReal.ofReal (Gamma α * r ^ (-α)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi hα hr
  have hpos : 0 < (1 / r) ^ α * Gamma α := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h ▸ hpos.ne')), h, one_div,
    inv_rpow hr.le, rpow_neg hr.le, mul_comm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have : 0 < t := ht
  positivity

/-- The Schwinger representation of a Riesz kernel, as an integral of Gaussians. -/
private lemma ofReal_Gamma_mul_norm_rpow {F : Type*} [NormedAddCommGroup F] {h c : ℝ}
    (hc : 0 < h - c) {v : F} (hv : v ≠ 0) :
    ENNReal.ofReal (Gamma (h - c) * ‖v‖ ^ (2 * c - 2 * h)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (h - c - 1) * exp (-(‖v‖ ^ 2 * t))) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [lintegral_rpow_mul_exp_neg_mul hc (by positivity), ← rpow_natCast, ← rpow_mul hv0.le]
  congr 3
  push_cast
  ring

/-- The integral of a product of two Gaussians with centres `0` and `w`. -/
private lemma lintegral_exp_neg_add_mul_sq (w : E) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫⁻ z : E, ENNReal.ofReal (exp (-(‖z‖ ^ 2 * t)) * exp (-(‖z - w‖ ^ 2 * s))) =
      ENNReal.ofReal ((π / (t + s)) ^ (finrank ℝ E / 2 : ℝ) *
        exp (-(t * s / (t + s) * ‖w‖ ^ 2))) := by
  have hts : 0 < t + s := add_pos ht hs
  -- Complete the square about the weighted midpoint `(s / (t + s)) w`.
  have hsq (z : E) : exp (-(‖z‖ ^ 2 * t)) * exp (-(‖z - w‖ ^ 2 * s)) =
      exp (-(t + s) * ‖z - (s / (t + s)) • w‖ ^ 2) * exp (-(t * s / (t + s) * ‖w‖ ^ 2)) := by
    rw [← exp_add, ← exp_add, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
      norm_of_nonneg (by positivity)]
    congr 1
    field_simp
    ring
  have hG := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hts
  have hpos : 0 < (π / (t + s)) ^ (finrank ℝ E / 2 : ℝ) := by positivity
  simp_rw [hsq]
  rw [lintegral_sub_right_eq_self
      (fun z : E ↦ ENNReal.ofReal (exp (-(t + s) * ‖z‖ ^ 2) * exp (-(t * s / (t + s) * ‖w‖ ^ 2)))),
    ← ofReal_integral_eq_lintegral_ofReal
      ((Integrable.of_integral_ne_zero (hG ▸ hpos.ne')).mul_const _)
      (ae_of_all _ fun z ↦ by positivity), integral_mul_const, hG]

/-- The substitution `s = t u` in the integral over the second Schwinger parameter: it separates the
overall scale `t` from the ratio `u`. -/
private lemma lintegral_schwinger_comp_mul {a b h r t : ℝ} (ht0 : 0 < t) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (h - a - 1) * s ^ (h - b - 1)) *
        ENNReal.ofReal ((π / (t + s)) ^ h * exp (-(t * s / (t + s) * r ^ 2))) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (π ^ h * u ^ (h - b - 1) * (1 + u) ^ (-h)) *
        ENNReal.ofReal (t ^ (h - a - b - 1) * exp (-(u / (1 + u) * r ^ 2 * t))) := by
  have h1 := TauCeti.setLIntegral_comp_mul_left_mul_rpow
    (fun s ↦ ENNReal.ofReal (t ^ (h - a - 1)) *
      ENNReal.ofReal ((π / (t + s)) ^ h * exp (-(t * s / (t + s) * r ^ 2)))) ht0
    (S := Ioi 0) (T := Ioi 0) measurableSet_Ioi (fun x ↦ by simp [mul_pos_iff_of_pos_left ht0])
    Ioi_subset_Ici_self (h - b - 1)
  have h2 : ENNReal.ofReal (t ^ (h - b)) * ENNReal.ofReal (t ^ (-(h - b - 1 + 1))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← rpow_add ht0]
    simp
  calc _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (h - a - 1)) *
        ENNReal.ofReal ((π / (t + s)) ^ h * exp (-(t * s / (t + s) * r ^ 2))) *
          ENNReal.ofReal (s ^ (h - b - 1)) := by
        refine lintegral_congr fun s ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ENNReal.ofReal (t ^ (h - b)) * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (h - a - 1)) *
        ENNReal.ofReal ((π / (t + t * u)) ^ h * exp (-(t * (t * u) / (t + t * u) * r ^ 2))) *
          ENNReal.ofReal (u ^ (h - b - 1)) := by
        rw [h1, ← mul_assoc, h2, one_mul]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := hu
        have hu1 : 0 < 1 + u := by positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : t * (t * u) / (t + t * u) * r ^ 2 = u / (1 + u) * r ^ 2 * t := by
          field_simp
        have e2 : (π / (t + t * u)) ^ h = π ^ h * t ^ (-h) * (1 + u) ^ (-h) := by
          rw [show t + t * u = t * (1 + u) by ring, div_rpow pi_pos.le (by positivity),
            mul_rpow ht0.le hu1.le, rpow_neg ht0.le, rpow_neg hu1.le]
          field_simp
        have e3 : t ^ (h - a - b - 1) = t ^ (h - b) * t ^ (h - a - 1) * t ^ (-h) := by
          rw [← rpow_add ht0, ← rpow_add ht0]
          congr 1
          ring
        rw [e1, e2, e3]
        ring

/-- The two radial integrals left after the Gaussian integration: Euler's Gamma integral in the
overall scale and Euler's beta integral in the ratio of the two Schwinger parameters. -/
private lemma lintegral_lintegral_schwinger {a b h r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < h) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (h - a - 1) * s ^ (h - b - 1)) *
        ENNReal.ofReal ((π / (t + s)) ^ h * exp (-(t * s / (t + s) * r ^ 2))) =
      ENNReal.ofReal (π ^ h * Gamma (h - a - b) * beta a b * r ^ (2 * (a + b - h))) := by
  set κ := h - a - b with hκ
  have hκ0 : 0 < κ := by linarith
  -- Integrate over the overall scale `t` first.
  have hinner (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (π ^ h * u ^ (h - b - 1) * (1 + u) ^ (-h)) *
        ENNReal.ofReal (t ^ (κ - 1) * exp (-(u / (1 + u) * r ^ 2 * t))) =
      ENNReal.ofReal (π ^ h * Gamma κ * r ^ (2 * (a + b - h))) *
        (ENNReal.ofReal ((1 + u) ^ (-(a + b))) * ENNReal.ofReal (u ^ (a - 1))) := by
    have hu0 : 0 < u := hu
    have hu1 : 0 < 1 + u := by positivity
    have hΓ : 0 < Gamma κ := Gamma_pos_of_pos hκ0
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_mul_exp_neg_mul hκ0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : (u / (1 + u) * r ^ 2) ^ (-κ) = u ^ (-κ) * (1 + u) ^ κ * r ^ (2 * (a + b - h)) := by
      rw [mul_rpow (by positivity) (by positivity), div_rpow hu0.le hu1.le, rpow_neg hu1.le,
        div_inv_eq_mul, ← rpow_natCast r 2, ← rpow_mul hr.le]
      congr 2
      rw [hκ]
      push_cast
      ring
    have e2 : u ^ (a - 1) = u ^ (h - b - 1) * u ^ (-κ) := by
      rw [← rpow_add hu0]
      congr 1
      rw [hκ]
      ring
    have e3 : (1 + u) ^ (-(a + b)) = (1 + u) ^ (-h) * (1 + u) ^ κ := by
      rw [← rpow_add hu1]
      congr 1
      rw [hκ]
      ring
    rw [e1, e2, e3]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ lintegral_schwinger_comp_mul ht,
    lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)),
    setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow ha (by linarith) one_pos, add_sub_cancel_left,
    one_rpow, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The convolution of two Riesz kernels, as a lower integral. -/
private lemma lintegral_norm_rpow_mul_norm_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < finrank ℝ E / 2) {w : E} (hw : w ≠ 0) :
    ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (2 * a - finrank ℝ E) * ‖z - w‖ ^ (2 * b - finrank ℝ E)) =
      ENNReal.ofReal (π ^ (finrank ℝ E / 2 : ℝ) *
        (Gamma a * Gamma b * Gamma (finrank ℝ E / 2 - a - b) /
          (Gamma (finrank ℝ E / 2 - a) * Gamma (finrank ℝ E / 2 - b) * Gamma (a + b))) *
        ‖w‖ ^ (2 * (a + b) - finrank ℝ E)) := by
  have : Nontrivial E := ⟨w, 0, hw⟩
  set h : ℝ := finrank ℝ E / 2 with hh
  have hd : (finrank ℝ E : ℝ) = 2 * h := by rw [hh]; ring
  have hα : 0 < h - a := by linarith
  have hβ : 0 < h - b := by linarith
  have hΓα := Gamma_pos_of_pos hα
  have hΓβ := Gamma_pos_of_pos hβ
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : ENNReal.ofReal (Gamma (h - a) * Gamma (h - b)) *
      ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (2 * a - 2 * h) * ‖z - w‖ ^ (2 * b - 2 * h)) =
      ENNReal.ofReal (π ^ h * Gamma (h - a - b) * beta a b * ‖w‖ ^ (2 * (a + b - h))) := by
    calc _ = ∫⁻ z : E, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (h - a - 1) * s ^ (h - b - 1)) *
            ENNReal.ofReal (exp (-(‖z‖ ^ 2 * t)) * exp (-(‖z - w‖ ^ 2 * s))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume w] with z hz hzw
          have hfac : ENNReal.ofReal (Gamma (h - a) * Gamma (h - b)) *
              ENNReal.ofReal (‖z‖ ^ (2 * a - 2 * h) * ‖z - w‖ ^ (2 * b - 2 * h)) =
              ENNReal.ofReal (Gamma (h - a) * ‖z‖ ^ (2 * a - 2 * h)) *
                ENNReal.ofReal (Gamma (h - b) * ‖z - w‖ ^ (2 * b - 2 * h)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
          rw [hfac, ofReal_Gamma_mul_norm_rpow hα hz,
            ofReal_Gamma_mul_norm_rpow hβ (sub_ne_zero.2 hzw),
            ← lintegral_mul_const _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := ht
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          have hs0 : 0 < s := hs
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : E,
          ENNReal.ofReal (t ^ (h - a - 1) * s ^ (h - b - 1)) *
            ENNReal.ofReal (exp (-(‖z‖ ^ 2 * t)) * exp (-(‖z - w‖ ^ 2 * s))) := by
          rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
          refine lintegral_congr fun t ↦ ?_
          rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (h - a - 1) * s ^ (h - b - 1)) *
            ENNReal.ofReal ((π / (t + s)) ^ h * exp (-(t * s / (t + s) * ‖w‖ ^ 2))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_add_mul_sq w ht hs]
      _ = _ := lintegral_lintegral_schwinger ha hb hab hw0
  have hne : ENNReal.ofReal (Gamma (h - a) * Gamma (h - b)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [hd, ← ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top, key,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [beta, show 2 * (a + b - h) = 2 * (a + b) - 2 * h by ring]
  field_simp

/-- The convolution of two Riesz kernels centred at `x` and `y`, as a lower integral. -/
private lemma lintegral_norm_sub_rpow_mul_norm_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < finrank ℝ E / 2) {x y : E} (hxy : x ≠ y) :
    ∫⁻ z : E,
      ENNReal.ofReal (‖x - z‖ ^ (2 * a - finrank ℝ E) * ‖z - y‖ ^ (2 * b - finrank ℝ E)) =
      ENNReal.ofReal (π ^ (finrank ℝ E / 2 : ℝ) *
        (Gamma a * Gamma b * Gamma (finrank ℝ E / 2 - a - b) /
          (Gamma (finrank ℝ E / 2 - a) * Gamma (finrank ℝ E / 2 - b) * Gamma (a + b))) *
        ‖x - y‖ ^ (2 * (a + b) - finrank ℝ E)) := by
  rw [norm_sub_rev x y, ← lintegral_norm_rpow_mul_norm_sub_rpow ha hb hab (sub_ne_zero.2 hxy.symm),
    ← lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal
      (‖z‖ ^ (2 * a - finrank ℝ E) * ‖z - (y - x)‖ ^ (2 * b - finrank ℝ E))) x]
  simp only [sub_sub_sub_cancel_right, norm_sub_rev x]

/-- **Convergence of the convolution of two Riesz kernels**: for `a, b > 0` with `a + b < d / 2`
and `x ≠ y`, the function `z ↦ ‖x - z‖ ^ (2 a - d) ‖z - y‖ ^ (2 b - d)` is integrable. -/
theorem integrable_norm_sub_rpow_mul_norm_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < finrank ℝ E / 2) {x y : E} (hxy : x ≠ y) :
    Integrable fun z : E ↦
      ‖x - z‖ ^ (2 * a - finrank ℝ E) * ‖z - y‖ ^ (2 * b - finrank ℝ E) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity),
    lintegral_norm_sub_rpow_mul_norm_sub_rpow ha hb hab hxy]
  exact ENNReal.ofReal_lt_top

/-- **The composition formula for Riesz kernels**: for `a, b > 0` with `a + b < d / 2` and
`x ≠ y`, the integral of `‖x - z‖ ^ (2 a - d) ‖z - y‖ ^ (2 b - d)` over `z` is
`‖x - y‖ ^ (2 (a + b) - d)` times the constant
`π ^ (d / 2) Γ(a) Γ(b) Γ(d/2 - a - b) / (Γ(d/2 - a) Γ(d/2 - b) Γ(a + b))`. -/
theorem integral_norm_sub_rpow_mul_norm_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < finrank ℝ E / 2) {x y : E} (hxy : x ≠ y) :
    ∫ z : E, ‖x - z‖ ^ (2 * a - finrank ℝ E) * ‖z - y‖ ^ (2 * b - finrank ℝ E) =
      π ^ (finrank ℝ E / 2 : ℝ) *
        (Gamma a * Gamma b * Gamma (finrank ℝ E / 2 - a - b) /
          (Gamma (finrank ℝ E / 2 - a) * Gamma (finrank ℝ E / 2 - b) * Gamma (a + b))) *
        ‖x - y‖ ^ (2 * (a + b) - finrank ℝ E) := by
  have h₁ := Gamma_pos_of_pos (show 0 < finrank ℝ E / 2 - a - b by linarith)
  have h₂ := Gamma_pos_of_pos (show 0 < finrank ℝ E / 2 - a by linarith)
  have h₃ := Gamma_pos_of_pos (show 0 < finrank ℝ E / 2 - b by linarith)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ by positivity) (by fun_prop),
    lintegral_norm_sub_rpow_mul_norm_sub_rpow ha hb hab hxy, ENNReal.toReal_ofReal (by positivity)]

end EpsilonEridani
