/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
public import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Integrals of powers of `‖k‖ ^ 2 + M`

On a finite-dimensional real normed space `V` of dimension `d`, with an additive Haar measure,
this file determines when `k ↦ (‖k‖ ^ 2 + M) ^ (-ν)` is integrable for a positive constant `M`,
and computes its integral when `V` is an inner product space with its canonical Lebesgue measure:

`∫ k : V, (‖k‖ ^ 2 + M) ^ (-ν) = π ^ (d / 2) Γ(ν - d / 2) / Γ(ν) · M ^ (d / 2 - ν)`,

for `ν > d / 2`. For `ν ≤ d / 2` (and `d > 0`) the function is not integrable and its lower
Lebesgue integral is `∞`. At `M = 0` the lower integral is `∞` for every exponent `ν`, because the
function is homogeneous of degree `-2 ν` and the conditions for convergence at the origin and at
infinity are incompatible.

In quantum field theory this is the Euclidean one-loop tadpole integral with a propagator of
squared mass `M` raised to the power `ν`; the measure `d ^ d k / π ^ (d / 2)` removes the factor
`π ^ (d / 2)`. The value with `M = m ^ 2` and `ν = 1` continued in `d` is the tadpole
`Γ(1 - d / 2) (m ^ 2) ^ (d / 2 - 1)` of dimensional regularisation, and the statement at `M = 0`
is the reason the massless tadpole has no convergent value in any dimension (Smirnov,
*Evaluating Feynman Integrals*, ch. 2–3; Weinzierl, *Feynman Integrals*, ch. 2).

All the statements reduce, by the dilation `k ↦ √M • k`, to the case `M = 1`, which is the
Japanese bracket `(1 + ‖k‖ ^ 2) ^ (-r / 2)` with `r = 2 ν` treated in Tau Ceti
(`TauCeti.integral_rpow_neg_one_add_norm_sq`, `TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq`).

## Main statements

* `EpsilonEridani.integrable_rpow_neg_norm_sq_add_iff`: for `M > 0` and `V` non-trivial,
  `k ↦ (‖k‖ ^ 2 + M) ^ (-ν)` is integrable if and only if `d / 2 < ν`.
* `EpsilonEridani.lintegral_rpow_neg_norm_sq_add_eq_mul`: the scaling law
  `∫⁻ (‖k‖ ^ 2 + M) ^ (-ν) = M ^ (d / 2 - ν) ∫⁻ (‖k‖ ^ 2 + 1) ^ (-ν)`, for every `ν`.
* `EpsilonEridani.integral_rpow_neg_norm_sq_add`, `EpsilonEridani.lintegral_rpow_neg_norm_sq_add`:
  the closed form above, as a Bochner and as a lower Lebesgue integral.
* `EpsilonEridani.lintegral_rpow_neg_norm_sq_add_eq_top`: the lower integral is `∞` for
  `ν ≤ d / 2`.
* `EpsilonEridani.lintegral_rpow_neg_norm_sq_eq_top`: the lower integral of `(‖k‖ ^ 2) ^ (-ν)` is
  `∞` for every `ν`.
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
  -- The Jacobian `√M ^ d` combines with the factor `M ^ (-ν)` into `M ^ (d / 2 - ν)`.
  have hc : |√M ^ finrank ℝ V| * M ^ (-ν) = M ^ ((finrank ℝ V : ℝ) / 2 - ν) := by
    rw [abs_of_nonneg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hM.le, ← Real.rpow_add hM, one_div_mul_eq_div, sub_eq_add_neg]
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), hc]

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
  exact hni ⟨(by fun_prop : Measurable fun k : V ↦ (‖k‖ ^ 2 + M) ^ (-ν)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun k ↦ by positivity)).2 (lt_top_iff_ne_top.2 h)⟩

/-- **The massless tadpole diverges.** On a non-trivial finite-dimensional space, the lower
Lebesgue integral of `(‖k‖ ^ 2) ^ (-ν)` is infinite for every exponent `ν` and every additive Haar
measure. -/
theorem lintegral_rpow_neg_norm_sq_eq_top [Nontrivial V] (ν : ℝ) :
    ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2) ^ (-ν)) ∂μ = ∞ := by
  set d : ℝ := (finrank ℝ V : ℝ)
  set I := ∫⁻ k : V, ENNReal.ofReal ((‖k‖ ^ 2) ^ (-ν)) ∂μ
  have hd : 0 < d := Nat.cast_pos.2 finrank_pos
  rcases eq_or_ne ν (d / 2) with hν | hν
  · -- At `ν = d / 2 > 0` the integrand dominates the divergent one with `M = 1`.
    refine top_unique ((lintegral_rpow_neg_norm_sq_add_eq_top μ one_pos hν.le).symm.trans_le
      (lintegral_mono_ae ((Measure.ae_ne μ 0).mono fun k hk ↦ ENNReal.ofReal_le_ofReal ?_)))
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  -- Otherwise the integrand is homogeneous of degree `-2 ν ≠ -d`: the dilate of `I` by `2` is both
  -- `2 ^ (-2 ν) I` and `2 ^ (-d) I`, so the positive integral `I` cannot be finite.
  have hI₀ : I ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff (by fun_prop)] at h0
    obtain ⟨k, hk, hk0⟩ := (h0.and (Measure.ae_ne μ 0)).exists
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne' hk
  have hdil := Measure.lintegral_comp_smul μ (fun k : V ↦ ENNReal.ofReal ((‖k‖ ^ 2) ^ (-ν)))
    (two_ne_zero (α := ℝ))
  have hpt (k : V) : (‖(2 : ℝ) • k‖ ^ 2) ^ (-ν) = (2 : ℝ) ^ (-(2 * ν)) * (‖k‖ ^ 2) ^ (-ν) := by
    rw [norm_smul, mul_pow, Real.mul_rpow (by positivity) (by positivity), Real.norm_two,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, mul_neg]
  simp only [hpt, ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at hdil
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hdil
  by_contra hItop
  have h2 := (ENNReal.mul_left_inj hI₀ hItop).1 hdil
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg zero_le_two _) (abs_nonneg _),
    abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
    Real.rpow_right_inj two_pos (by norm_num)] at h2
  exact hν (by linarith)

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
  have hs : 0 < √M := Real.sqrt_pos.2 hM
  have h (k : V) : (‖k‖ ^ 2 + M) ^ (-ν) = M ^ (-ν) * (1 + ‖(√M)⁻¹ • k‖ ^ 2) ^ (-(2 * ν) / 2) := by
    rw [← rpow_neg_norm_sq_add_eq, ← rpow_neg_norm_sqrt_smul_sq_add hM.le,
      smul_inv_smul₀ hs.ne']
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x : V ↦ (1 + ‖x‖ ^ 2) ^ (-(2 * ν) / 2))
      hs.le, TauCeti.integral_rpow_neg_one_add_norm_sq (by linarith), smul_eq_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]
  have hsub : (2 * ν - finrank ℝ V) / 2 = ν - (finrank ℝ V : ℝ) / 2 := by ring
  have hν2 : 2 * ν / 2 = ν := by ring
  rw [hsub, hν2, Real.rpow_sub hM, Real.rpow_neg hM.le]
  field_simp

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
