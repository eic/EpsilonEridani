/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
public import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integrals of powers of `‖k‖ ^ 2 + M`

On a finite-dimensional real normed space `V` of dimension `d`, with an additive Haar measure,
this file determines when `k ↦ (‖k‖ ^ 2 + M) ^ (-ν)` is integrable for a positive constant `M`,
and computes its integral when `V` is an inner product space with its canonical Lebesgue measure:

`∫ k : V, (‖k‖ ^ 2 + M) ^ (-ν) = π ^ (d / 2) Γ(ν - d / 2) / Γ(ν) · M ^ (d / 2 - ν)`,

for `ν > d / 2`. For `ν ≤ d / 2` (and `d > 0`) the function is not integrable and its lower
Lebesgue integral is `∞`. At `M = 0` (and `d > 0`) the lower integral is `∞` for every exponent
`ν`, because the function is homogeneous of degree `-2 ν` and the conditions for convergence at the
origin and at infinity are incompatible.

In quantum field theory this is the Euclidean one-loop tadpole integral with a propagator of
squared mass `M` raised to the power `ν`; the measure `d ^ d k / π ^ (d / 2)` removes the factor
`π ^ (d / 2)`. The value with `M = m ^ 2` and `ν = 1` continued in `d` is the tadpole
`Γ(1 - d / 2) (m ^ 2) ^ (d / 2 - 1)` of dimensional regularisation, and the statement at `M = 0`
is the reason the massless tadpole has no convergent value in any dimension (Smirnov,
*Evaluating Feynman Integrals*, ch. 2–3; Weinzierl, *Feynman Integrals*, ch. 2).

The statements about `(‖k‖ ^ 2 + M) ^ (-ν)` with `M > 0` reduce, by the dilation `k ↦ √M • k`, to
the case `M = 1`, which is the Japanese bracket `(1 + ‖k‖ ^ 2) ^ (-r / 2)` with `r = 2 ν` treated in
Tau Ceti (`TauCeti.integral_rpow_neg_one_add_norm_sq`,
`TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq`).
The massless statement is the case `p = -2 ν` of Tau Ceti's non-integrability of every power of
the norm (`MeasureTheory.Measure.not_integrable_norm_sub_rpow`).

The file also determines when `x ↦ (M + ‖x‖) ^ (-r)`, a power of a function linear in the norm, is
integrable. This weight arises when the tadpole is integrated over a further variable `x` that
shifts its squared mass to `M + ‖x‖`. It lies between constant multiples of
`(‖x‖ ^ 2 + M ^ 2) ^ (-r / 2)`, so its threshold `d < r` is that of the tadpole at `ν = r / 2`.

## Main statements

* `EpsilonEridani.integrable_rpow_neg_norm_sq_add_iff`: for `M > 0` and `V` non-trivial,
  `k ↦ (‖k‖ ^ 2 + M) ^ (-ν)` is integrable if and only if `d / 2 < ν`.
* `EpsilonEridani.integrable_rpow_neg_const_add_norm_iff`: for `M > 0` and `V` non-trivial,
  `x ↦ (M + ‖x‖) ^ (-r)` is integrable if and only if `d < r`.
* `EpsilonEridani.integral_rpow_neg_norm_sq_add_eq_mul`,
  `EpsilonEridani.lintegral_rpow_neg_norm_sq_add_eq_mul`: the scaling law
  `∫ (‖k‖ ^ 2 + M) ^ (-ν) = M ^ (d / 2 - ν) ∫ (‖k‖ ^ 2 + 1) ^ (-ν)`, for every `ν`, as a Bochner
  and as a lower Lebesgue integral.
* `EpsilonEridani.integral_rpow_neg_norm_sq_add`, `EpsilonEridani.lintegral_rpow_neg_norm_sq_add`:
  the closed form above, as a Bochner and as a lower Lebesgue integral.
* `EpsilonEridani.lintegral_rpow_neg_norm_sq_add_eq_top`: for `V` non-trivial, the lower integral
  is `∞` for `ν ≤ d / 2`.
* `EpsilonEridani.lintegral_rpow_neg_norm_sq_eq_top`: for `V` non-trivial, the lower integral of
  `(‖k‖ ^ 2) ^ (-ν)` is `∞` for every `ν`.
-/

public section

open MeasureTheory Module Real Set
open scoped ENNReal

namespace EpsilonEridani

variable {V : Type*} [NormedAddCommGroup V]

/-- Dilating by `√M` factors `M ^ (-ν)` out of `(‖k‖ ^ 2 + M) ^ (-ν)`. -/
private theorem rpow_neg_norm_sqrt_smul_sq_add [NormedSpace ℝ V] {M : ℝ} (hM : 0 ≤ M) (ν : ℝ)
    (x : V) : (‖√M • x‖ ^ 2 + M) ^ (-ν) = M ^ (-ν) * (‖x‖ ^ 2 + 1) ^ (-ν) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg M), mul_pow, Real.sq_sqrt hM,
    ← Real.mul_rpow hM (by positivity), mul_add, mul_one]

/-- The function `(‖k‖ ^ 2 + M) ^ (-ν)` written in Tau Ceti's form of the rescaled Japanese bracket,
with `r = 2 ν`. -/
private theorem rpow_neg_norm_sq_add_eq (M ν : ℝ) (x : V) :
    (‖x‖ ^ 2 + M) ^ (-ν) = (M + ‖x‖ ^ 2) ^ (-(2 * ν) / 2) := by
  rw [add_comm, neg_div, mul_div_cancel_left₀ ν two_ne_zero]

/-- The Jacobian `√M ^ d` of the dilation by `√M` combines with `M ^ (-ν)` into
`M ^ (d / 2 - ν)`. -/
private theorem sqrt_pow_mul_rpow_neg {M : ℝ} (hM : 0 < M) (d : ℕ) (ν : ℝ) :
    √M ^ d * M ^ (-ν) = M ^ ((d : ℝ) / 2 - ν) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Real.rpow_add hM,
    one_div_mul_eq_div, sub_eq_add_neg]

section Integrability

variable [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

/-- For `M > 0` and `ν > d / 2`, where `d` is the dimension, `k ↦ (‖k‖ ^ 2 + M) ^ (-ν)` is
integrable for every additive Haar measure. -/
theorem integrable_rpow_neg_norm_sq_add {M ν : ℝ} (hM : 0 < M)
    (hν : (finrank ℝ V : ℝ) / 2 < ν) :
    Integrable (fun k : V ↦ (‖k‖ ^ 2 + M) ^ (-ν)) μ := by
  refine (TauCeti.integrable_rpow_neg_sq_add_norm_sq μ (Real.sqrt_ne_zero'.2 hM)
    (r := 2 * ν) (by linarith)).congr (.of_forall fun k ↦ ?_)
  simp only [Real.sq_sqrt hM.le, rpow_neg_norm_sq_add_eq]

/-- **Convergence of the tadpole integrand.** For `M > 0` on a non-trivial space of dimension `d`,
`k ↦ (‖k‖ ^ 2 + M) ^ (-ν)` is integrable for an additive Haar measure if and only if
`d / 2 < ν`. -/
theorem integrable_rpow_neg_norm_sq_add_iff [Nontrivial V] {M ν : ℝ} (hM : 0 < M) :
    Integrable (fun k : V ↦ (‖k‖ ^ 2 + M) ^ (-ν)) μ ↔ (finrank ℝ V : ℝ) / 2 < ν := by
  refine ⟨fun h ↦ ?_, integrable_rpow_neg_norm_sq_add μ hM⟩
  by_contra hν
  -- Dilating by `√M` reduces integrability to the case `M = 1`.
  rw [← integrable_comp_smul_iff μ _ (Real.sqrt_ne_zero'.2 hM)] at h
  simp only [rpow_neg_norm_sqrt_smul_sq_add hM.le] at h
  have h₁ := (integrable_const_mul_iff (IsUnit.mk0 _ (Real.rpow_pos_of_pos hM (-ν)).ne') _).1 h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : V)
  refine TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq μ (r := 2 * ν) (by linarith)
    isOpen_univ (fun _ _ _ _ ↦ mem_univ _) (mem_univ ξ) hξ ?_
  rw [integrableOn_univ]
  simpa only [rpow_neg_norm_sq_add_eq] using h₁

/-- For `M > 0` on a non-trivial space of dimension `d`, the function `x ↦ (M + ‖x‖) ^ (-r)` is
integrable for an additive Haar measure if and only if `d < r`. -/
theorem integrable_rpow_neg_const_add_norm_iff [Nontrivial V] {M r : ℝ} (hM : 0 < M) :
    Integrable (fun x : V ↦ (M + ‖x‖) ^ (-r)) μ ↔ (finrank ℝ V : ℝ) < r := by
  refine ⟨fun h ↦ ?_, fun hr ↦ TauCeti.integrable_add_norm_rpow_neg μ hr hM⟩
  -- The function dominates a multiple of `(‖x‖ ^ 2 + M ^ 2) ^ (-(r / 2))`.
  have hsq (x : V) : (M + ‖x‖) ^ (-r) = ((M + ‖x‖) ^ 2) ^ (-(r / 2)) := by
    rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, mul_neg,
      mul_div_cancel₀ r two_ne_zero]
  suffices hi : Integrable (fun x : V ↦ (‖x‖ ^ 2 + M ^ 2) ^ (-(r / 2))) μ by
    linarith [(integrable_rpow_neg_norm_sq_add_iff μ (by positivity)).1 hi]
  have hm : AEStronglyMeasurable (fun x : V ↦ (‖x‖ ^ 2 + M ^ 2) ^ (-(r / 2))) μ :=
    Measurable.aestronglyMeasurable (by fun_prop)
  rcases le_total 0 r with hr | hr
  · refine (h.const_mul ((2⁻¹ : ℝ) ^ (-(r / 2)))).mono' hm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), hsq, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [add_sq_le (a := M) (b := ‖x‖)]) (by linarith)
  · refine h.mono' hm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), hsq]
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_nonneg hM.le (norm_nonneg x)]) (by linarith)

/-- **Scaling law of the tadpole.** For `M > 0` and every exponent `ν`, the lower Lebesgue integral
of `(‖k‖ ^ 2 + M) ^ (-ν)` over a space of dimension `d` is `M ^ (d / 2 - ν)` times that of
`(‖k‖ ^ 2 + 1) ^ (-ν)`, for every additive Haar measure. -/
theorem lintegral_rpow_neg_norm_sq_add_eq_mul (ν : ℝ) {M : ℝ} (hM : 0 < M) :
    ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2 + M) ^ (-ν)) ∂μ =
      ENNReal.ofReal (M ^ ((finrank ℝ V : ℝ) / 2 - ν)) *
        ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2 + 1) ^ (-ν)) ∂μ := by
  have hs : √M ≠ 0 := Real.sqrt_ne_zero'.2 hM
  have h := Measure.lintegral_comp_inv_smul μ
    (fun x : V ↦ ENNReal.ofReal ((‖√M • x‖ ^ 2 + M) ^ (-ν))) hs
  simp only [smul_inv_smul₀ hs, rpow_neg_norm_sqrt_smul_sq_add hM.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)] at h
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity), sqrt_pow_mul_rpow_neg hM]

/-- **Scaling law of the tadpole, as a Bochner integral.** For `M > 0` and every exponent `ν`, the
integral of `(‖k‖ ^ 2 + M) ^ (-ν)` over a space of dimension `d` is `M ^ (d / 2 - ν)` times that of
`(‖k‖ ^ 2 + 1) ^ (-ν)`, for every additive Haar measure. No integrability is assumed: when the
integrands are not integrable both sides are `0`. -/
theorem integral_rpow_neg_norm_sq_add_eq_mul (ν : ℝ) {M : ℝ} (hM : 0 < M) :
    ∫ k : V, (‖k‖ ^ 2 + M) ^ (-ν) ∂μ =
      M ^ ((finrank ℝ V : ℝ) / 2 - ν) * ∫ k : V, (‖k‖ ^ 2 + 1) ^ (-ν) ∂μ := by
  have hs : 0 < √M := Real.sqrt_pos.2 hM
  have h (k : V) : (‖k‖ ^ 2 + M) ^ (-ν) = M ^ (-ν) * (‖(√M)⁻¹ • k‖ ^ 2 + 1) ^ (-ν) := by
    rw [← rpow_neg_norm_sqrt_smul_sq_add hM.le, smul_inv_smul₀ hs.ne']
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun x : V ↦ (‖x‖ ^ 2 + 1) ^ (-ν)) hs.le,
    smul_eq_mul, ← mul_assoc, mul_comm (M ^ (-ν)), sqrt_pow_mul_rpow_neg hM]

/-- **The divergent tadpole.** For `M > 0` and `ν ≤ d / 2` on a non-trivial space of dimension
`d`, the lower Lebesgue integral of `(‖k‖ ^ 2 + M) ^ (-ν)` is infinite, for every additive Haar
measure. -/
theorem lintegral_rpow_neg_norm_sq_add_eq_top [Nontrivial V] {M ν : ℝ} (hM : 0 < M)
    (hν : ν ≤ (finrank ℝ V : ℝ) / 2) :
    ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2 + M) ^ (-ν)) ∂μ = ∞ := by
  have hni : ¬ Integrable (fun k : V ↦ (‖k‖ ^ 2 + M) ^ (-ν)) μ := by
    rw [integrable_rpow_neg_norm_sq_add_iff μ hM]
    exact not_lt.2 hν
  by_contra h
  exact hni ((lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun _ ↦ by positivity)).1 h)

/-- **The massless tadpole diverges.** On a non-trivial finite-dimensional space, the lower
Lebesgue integral of `(‖k‖ ^ 2) ^ (-ν)` is infinite for every exponent `ν` and every additive Haar
measure. -/
theorem lintegral_rpow_neg_norm_sq_eq_top [Nontrivial V] (ν : ℝ) :
    ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2) ^ (-ν)) ∂μ = ∞ := by
  -- The integrand is the power `‖k‖ ^ (-2 ν)` of the norm, which is never integrable.
  have hpt (k : V) : (‖k‖ ^ 2) ^ (-ν) = ‖k‖ ^ (-(2 * ν)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_neg]
  have hni : ¬ Integrable (fun k : V ↦ (‖k‖ ^ 2) ^ (-ν)) μ := by
    simpa only [sub_zero, hpt] using Measure.not_integrable_norm_sub_rpow μ (-(2 * ν)) 0
  by_contra h
  exact hni ((lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun _ ↦ by positivity)).1 h)

end Integrability

section Value

variable [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Euclidean tadpole integral.** On a real inner product space of dimension `d`, for
`M > 0` and `ν > d / 2`,
`∫ k, (‖k‖ ^ 2 + M) ^ (-ν) = π ^ (d / 2) Γ(ν - d / 2) / Γ(ν) · M ^ (d / 2 - ν)`. -/
theorem integral_rpow_neg_norm_sq_add {M ν : ℝ} (hM : 0 < M) (hν : (finrank ℝ V : ℝ) / 2 < ν) :
    ∫ k : V, (‖k‖ ^ 2 + M) ^ (-ν) =
      π ^ ((finrank ℝ V : ℝ) / 2) * Gamma (ν - (finrank ℝ V : ℝ) / 2) / Gamma ν *
        M ^ ((finrank ℝ V : ℝ) / 2 - ν) := by
  rw [integral_rpow_neg_norm_sq_add_eq_mul volume ν hM]
  simp_rw [rpow_neg_norm_sq_add_eq 1 ν]
  rw [TauCeti.integral_rpow_neg_one_add_norm_sq (by linarith)]
  have hsub : (2 * ν - finrank ℝ V) / 2 = ν - (finrank ℝ V : ℝ) / 2 := by ring
  rw [hsub, mul_div_cancel_left₀ ν two_ne_zero, mul_comm]

/-- **The Euclidean tadpole integral, as a lower Lebesgue integral.** On a real inner product
space of dimension `d`, for `M > 0` and `ν > d / 2`, the lower Lebesgue integral of
`(‖k‖ ^ 2 + M) ^ (-ν)` is `π ^ (d / 2) Γ(ν - d / 2) / Γ(ν) · M ^ (d / 2 - ν)`. -/
theorem lintegral_rpow_neg_norm_sq_add {M ν : ℝ} (hM : 0 < M)
    (hν : (finrank ℝ V : ℝ) / 2 < ν) :
    ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2 + M) ^ (-ν)) =
      ENNReal.ofReal (π ^ ((finrank ℝ V : ℝ) / 2) * Gamma (ν - (finrank ℝ V : ℝ) / 2) /
        Gamma ν * M ^ ((finrank ℝ V : ℝ) / 2 - ν)) := by
  rw [← integral_rpow_neg_norm_sq_add hM hν, ofReal_integral_eq_lintegral_ofReal
    (integrable_rpow_neg_norm_sq_add volume hM hν) (.of_forall fun k ↦ by positivity)]

end Value

end EpsilonEridani
