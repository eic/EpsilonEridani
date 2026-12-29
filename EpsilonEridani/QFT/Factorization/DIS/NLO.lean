/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Species
public import EpsilonEridani.QFT.Factorization.DIS.Coefficient
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import EpsilonEridani.Mathematics.Calculus.IntegralRpow
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.LogPower
import EpsilonEridani.QFT.Factorization.Evolution.Kernel.Consistency

/-!
# The one-loop gluon coefficient for electromagnetic DIS

The massless gluon coefficient of `F₂ / x` in the modified minimal subtraction scheme is an
ordinary kernel with integrable logarithms at both endpoints. We give its pairing with test
functions and its scale dependence, including the shift of its Mellin moments for real `N > 0`.
We also compute its first moment.

We use the normalization of Lappi, Mäntysaari, Paukkunen and Tevio,
[*Next-to-leading order evolution of structure functions without PDFs*][lappi],
equations (6) and (A7).
In the expansion in `α_s / (2π)`, the gluon term for each quark–antiquark pair is the
convolution with twice this coefficient, weighted by the squared quark charge.

[lappi]: https://arxiv.org/abs/2412.09589
-/

public section

namespace EpsilonEridani.QFT.Factorization.DIS

open EpsilonEridani.QFT.Factorization.Convolution
open Evolution MeasureTheory Particles.Parton Particles.Parton.PDF QCD Real Set intervalIntegral

variable (c : ColorFactors)

/-- The one-loop massless MS-bar gluon coefficient of `F₂ / x`, per quark or antiquark.
The argument `t` is `log (μ_F² / Q²)`. The coefficient acts by integration over `[0, 1]`,
so its values at the two endpoints have no effect. -/
noncomputable def msbarF2Gluon (t : ℝ) : KernelForm :=
  ⟨fun z => (pqg c).regular z * (log (1 - z) - log z - t) +
    c.tF * (8 * z * (1 - z) - 1), 0, 0⟩

/-- The regular part consists of a logarithmic term proportional to the leading-order
quark-in-gluon kernel and a quadratic polynomial. -/
@[simp] theorem msbarF2Gluon_regular (t z : ℝ) :
    (msbarF2Gluon c t).regular z =
      (pqg c).regular z * (log (1 - z) - log z - t) + c.tF * (8 * z * (1 - z) - 1) :=
  (rfl)

/-- The gluon coefficient contains no plus distribution. -/
@[simp] theorem msbarF2Gluon_plusCoeff (t : ℝ) : (msbarF2Gluon c t).plusCoeff = 0 := (rfl)

/-- The gluon coefficient contains no delta term. -/
@[simp] theorem msbarF2Gluon_deltaCoeff (t : ℝ) : (msbarF2Gluon c t).deltaCoeff = 0 := (rfl)

/-- Acting on a test function, the gluon coefficient is the integral of the regular
part against that function. -/
theorem pairing_msbarF2Gluon (t : ℝ) (φ : ℝ → ℝ) :
    (msbarF2Gluon c t).pairing φ =
      ∫ z in (0 : ℝ)..1, (msbarF2Gluon c t).regular z * φ z := by
  simp [KernelForm.pairing_def]

/-- On `x ∈ (0, 1]`, the MS-bar gluon coefficient convolves with a density by integrating
its regular part against the Mellin weight `f (x / z) / z` from `x` to `1`. -/
theorem convolve_pairing_msbarF2Gluon (t : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    CoefficientFunctional.convolve (msbarF2Gluon c t).pairing f x =
      ∫ z in x..1, (msbarF2Gluon c t).regular z * (f (x / z) / z) := by
  simp only [KernelForm.convolve_pairing_of_mem _ _ hx, msbarF2Gluon_plusCoeff,
    msbarF2Gluon_deltaCoeff, zero_mul, add_zero, mellinConv_apply_of_mem _ _ hx,
    integral_of_le hx.2, integral_Icc_eq_integral_Ioc, mul_div_assoc]

/-- On `x ∈ (0, 1]`, the coefficient sum with the charge-weighted one-loop MS-bar gluon
coefficient splits into the quark and antiquark convolutions and the gluon integral.
The densities are evaluated at `muF2 = μ_F²`, with `t = log (μ_F² / Q²)` for hard scale `Q²`. -/
theorem loCoefficientStructureFunction_eq_sum_add_integral_msbarF2Gluon
    {Flavor : Type} [Fintype Flavor] (f : Pdf (Species Flavor)) (e : Flavor → ℝ)
    (t : ℝ) (C : Species Flavor → ℝ → CoefficientFunctional) {x muF2 : ℝ}
    (hx : x ∈ Ioc 0 1)
    (hG : C .gluon muF2 = (2 * ∑ i, e i ^ 2) • (msbarF2Gluon c t).pairing) :
    loCoefficientStructureFunction (fun i _ q => C i q) f x muF2 =
      (∑ i, (C (.quark i) muF2).convolve (fun w => f (.quark i) w muF2) x) +
      (∑ i, (C (.antiquark i) muF2).convolve (fun w => f (.antiquark i) w muF2) x) +
      (2 * ∑ i, e i ^ 2) *
        ∫ z in x..1, (msbarF2Gluon c t).regular z * (f .gluon (x / z) muF2 / z) := by
  simp only [loCoefficientStructureFunction_of_mem _ _ hx, Species.sum_univ, hG,
    CoefficientFunctional.convolve_smul, convolve_pairing_msbarF2Gluon c t _ hx]

private theorem intervalIntegrable_pqg_regular_mul_log_sub_log :
    IntervalIntegrable (fun z => (pqg c).regular z * (log (1 - z) - log z)) volume 0 1 :=
  (intervalIntegrable_log_one_sub.sub intervalIntegrable_log').continuousOn_mul
    (continuous_pqg_regular c).continuousOn

private theorem continuous_msbarF2Gluon_polynomial :
    Continuous (fun z : ℝ => c.tF * (8 * z * (1 - z) - 1)) := by
  fun_prop

/-- At every factorization scale, the regular coefficient times the Mellin weight
`z ^ (N - 1)` is integrable on `[0, 1]` for real `N > 0`. -/
theorem intervalIntegrable_msbarF2Gluon_regular_mul_rpow (t : ℝ) {N : ℝ} (hN : 0 < N) :
    IntervalIntegrable (fun z => (msbarF2Gluon c t).regular z * z ^ (N - 1)) volume 0 1 := by
  have hNp : -1 < N - 1 := by linarith
  have hpow : IntervalIntegrable (fun z : ℝ => z ^ (N - 1)) volume 0 1 :=
    intervalIntegrable_rpow' hNp
  have hlog : IntervalIntegrable (fun z : ℝ => z ^ (N - 1) * log z) volume 0 1 := by
    simpa only [pow_one] using TauCeti.intervalIntegrable_rpow_mul_log_pow hNp 1
  have hweighted := ((intervalIntegrable_rpow_mul_log_one_sub hNp).sub hlog).sub (hpow.const_mul t)
  refine ((hweighted.continuousOn_mul (continuous_pqg_regular c).continuousOn).add
    (hpow.continuousOn_mul (continuous_msbarF2Gluon_polynomial c).continuousOn)).congr ?_
  intro z _
  simp only [msbarF2Gluon_regular]
  ring

/-- The two logarithmic endpoint singularities are integrable, at every factorization scale. -/
theorem intervalIntegrable_msbarF2Gluon_regular (t : ℝ) :
    IntervalIntegrable (msbarF2Gluon c t).regular volume 0 1 := by
  simpa only [sub_self, Real.rpow_zero, mul_one] using
    intervalIntegrable_msbarF2Gluon_regular_mul_rpow c t zero_lt_one

/-- The explicit scale dependence of the pairing is affine, with slope given by the negative
leading-order quark-in-gluon pairing. The hypotheses permit test functions obtained from a
density in a Mellin convolution. -/
theorem pairing_msbarF2Gluon_eq_sub (t : ℝ) (φ : ℝ → ℝ)
    (h₀ : IntervalIntegrable (fun z => (msbarF2Gluon c 0).regular z * φ z) volume 0 1)
    (hP : IntervalIntegrable (fun z => (pqg c).regular z * φ z) volume 0 1) :
    (msbarF2Gluon c t).pairing φ =
      (msbarF2Gluon c 0).pairing φ - t * (pqg c).pairing φ := by
  have hsplit : ∀ z, (msbarF2Gluon c t).regular z * φ z =
      (msbarF2Gluon c 0).regular z * φ z - t * ((pqg c).regular z * φ z) := by
    intro z
    simp only [msbarF2Gluon_regular]
    ring
  rw [pairing_msbarF2Gluon, pairing_msbarF2Gluon, integral_congr (fun z _ => hsplit z),
    integral_sub h₀ (hP.const_mul t), intervalIntegral.integral_const_mul, KernelForm.pairing_def]
  simp [pqg_plusCoeff, pqg_deltaCoeff]

/-- At fixed test function, differentiating the coefficient pairing with respect to
`log (μ_F² / Q²)` gives the negative leading-order quark-in-gluon pairing. -/
theorem hasDerivAt_pairing_msbarF2Gluon (t : ℝ) (φ : ℝ → ℝ)
    (h₀ : IntervalIntegrable (fun z => (msbarF2Gluon c 0).regular z * φ z) volume 0 1)
    (hP : IntervalIntegrable (fun z => (pqg c).regular z * φ z) volume 0 1) :
    HasDerivAt (fun s => (msbarF2Gluon c s).pairing φ) (-(pqg c).pairing φ) t := by
  have hscale : (fun s => (msbarF2Gluon c s).pairing φ) =
      fun s => (msbarF2Gluon c 0).pairing φ - s * (pqg c).pairing φ :=
    funext fun s => pairing_msbarF2Gluon_eq_sub c s φ h₀ hP
  rw [hscale]
  exact (hasDerivAt_mul_const (x := t) ((pqg c).pairing φ)).const_sub
    ((msbarF2Gluon c 0).pairing φ)

/-- For real `N > 0`, the Mellin moment shifts from its hard-scale value by
`-t` times the leading-order quark-in-gluon moment. -/
theorem moment_msbarF2Gluon_eq_sub (t : ℝ) {N : ℝ} (hN : 0 < N) :
    (msbarF2Gluon c t).moment N = (msbarF2Gluon c 0).moment N -
      t * (c.tF * (N ^ 2 + N + 2) / (N * (N + 1) * (N + 2))) := by
  have hpow : IntervalIntegrable (fun z : ℝ => z ^ (N - 1)) volume 0 1 :=
    intervalIntegrable_rpow' (by linarith)
  calc
    _ = (msbarF2Gluon c 0).moment N - t * (pqg c).moment N := by
      simp only [KernelForm.moment_def]
      exact pairing_msbarF2Gluon_eq_sub c t _
        (intervalIntegrable_msbarF2Gluon_regular_mul_rpow c 0 hN)
        (hpow.continuousOn_mul (continuous_pqg_regular c).continuousOn)
    _ = _ := by rw [moment_pqg c hN]

private theorem moment_msbarF2Gluon_zero_scale_one :
    (msbarF2Gluon c 0).moment 1 = c.tF / 3 := by
  have hint : ∫ z in (0 : ℝ)..1, c.tF * (8 * z * (1 - z) - 1) = c.tF / 3 := by
    have h := EpsilonEridani.integral_cubic_mul_rpow (-c.tF) (8 * c.tF) (-8 * c.tF) 0
      (s := 0) (by norm_num)
    simp only [zero_mul, add_zero, Real.rpow_zero, mul_one, zero_div] at h
    calc
      _ = ∫ z in (0 : ℝ)..1, -c.tF + 8 * c.tF * z + -8 * c.tF * z ^ 2 :=
        integral_congr fun z _ => by ring
      _ = c.tF / 3 := by
        rw [h]
        ring
  simp only [KernelForm.moment_def, sub_self, Real.rpow_zero, pairing_msbarF2Gluon, mul_one,
    msbarF2Gluon_regular, sub_zero]
  rw [integral_add (intervalIntegrable_pqg_regular_mul_log_sub_log c)
    ((continuous_msbarF2Gluon_polynomial c).intervalIntegrable 0 1), hint]
  have hP := (continuous_pqg_regular c).continuousOn (s := uIcc (0 : ℝ) 1)
  simp only [mul_sub]
  -- The quark-in-gluon kernel is invariant under reflection `z ↦ 1 - z`.
  rw [integral_sub (intervalIntegrable_log_one_sub.continuousOn_mul hP)
    (intervalIntegrable_log'.continuousOn_mul hP),
    integral_pqg_regular_mul_comp_one_sub (c := c) log, sub_self, zero_add]

/-- The Mellin moment at `N = 1` is `T_F / 3` at the hard scale, with a shift
`-(2 T_F / 3) log (μ_F² / Q²)` at a general factorization scale. -/
@[simp] theorem moment_msbarF2Gluon_one (t : ℝ) :
    (msbarF2Gluon c t).moment 1 = c.tF / 3 - t * (2 * c.tF / 3) := by
  rw [moment_msbarF2Gluon_eq_sub c t zero_lt_one, moment_msbarF2Gluon_zero_scale_one]
  ring

end EpsilonEridani.QFT.Factorization.DIS
