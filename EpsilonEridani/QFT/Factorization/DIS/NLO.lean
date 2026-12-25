/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.LogPower

/-!
# The one-loop gluon coefficient for electromagnetic DIS

The massless gluon coefficient of `F₂ / x` in the modified minimal subtraction scheme is an
ordinary kernel with integrable logarithms at both endpoints. We give its pairing with test
functions, the dependence on the factorization scale, and its first Mellin moment.

We use the normalization of Lappi, Mäntysaari, Paukkunen and Tevio,
[*Next-to-leading order evolution of structure functions without PDFs*][lappi],
equations (6) and (A7).
In the expansion in `α_s / (2π)`, the gluon term for each quark–antiquark pair is the
convolution with twice this coefficient, weighted by the squared quark charge.

[lappi]: https://arxiv.org/abs/2412.09589
-/

public section

namespace EpsilonEridani.QFT.Factorization.DIS

open Evolution MeasureTheory QCD Real Set intervalIntegral

variable (c : ColorFactors)

/-- The one-loop massless MS-bar gluon coefficient of `F₂ / x`, per quark or antiquark.
The argument `t` is `log (μ_F² / Q²)`. The coefficient acts by integration over `[0, 1]`,
so its values at the two endpoints have no effect. -/
noncomputable def msbarF2Gluon (t : ℝ) : KernelForm :=
  ⟨fun z => (pqg c).regular z * (log (1 - z) - log z - t) +
    c.tF * (8 * z * (1 - z) - 1), 0, 0⟩

/-- The regular part consists of a logarithmic term proportional to the leading-order
quark-in-gluon kernel and a quadratic polynomial. -/
theorem msbarF2Gluon_regular (t z : ℝ) :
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

private theorem intervalIntegrable_pqg_regular_mul_log_sub_log :
    IntervalIntegrable (fun z => (pqg c).regular z * (log (1 - z) - log z)) volume 0 1 := by
  have href : IntervalIntegrable (fun z : ℝ => log (1 - z)) volume 0 1 := by
    simpa using intervalIntegrable_one_sub_pow_mul_log_one_sub_pow 0 1
  have hP : Continuous (pqg c).regular := by
    rw [pqg_regular]
    fun_prop
  simpa only [mul_comm] using
    (href.sub intervalIntegrable_log').mul_continuousOn hP.continuousOn

/-- The two logarithmic endpoint singularities are integrable, at every factorization scale. -/
theorem intervalIntegrable_msbarF2Gluon_regular (t : ℝ) :
    IntervalIntegrable (msbarF2Gluon c t).regular volume 0 1 := by
  have hP : Continuous (fun z => (pqg c).regular z * t) := by
    simp only [pqg_regular]
    fun_prop
  have hpoly : Continuous (fun z : ℝ => c.tF * (8 * z * (1 - z) - 1)) := by fun_prop
  refine (((intervalIntegrable_pqg_regular_mul_log_sub_log c).sub
    (hP.intervalIntegrable 0 1)).add (hpoly.intervalIntegrable 0 1)).congr ?_
  intro z _
  simp only [msbarF2Gluon_regular, mul_sub]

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

private theorem integral_pqg_regular_mul_log_sub_log :
    ∫ z in (0 : ℝ)..1, (pqg c).regular z * (log (1 - z) - log z) = 0 := by
  -- Reflection preserves the splitting kernel and reverses the logarithmic difference.
  let f := fun z : ℝ => (pqg c).regular z * (log (1 - z) - log z)
  have href : ∀ z, f (1 - z) = -f z := by
    intro z
    simp only [f, pqg_regular, sub_sub_cancel]
    ring
  have h := integral_comp_sub_left f (a := (0 : ℝ)) (b := 1) 1
  simp only [href, sub_self, sub_zero, intervalIntegral.integral_neg] at h
  exact neg_eq_self.mp h

private theorem moment_msbarF2Gluon_zero_scale_one :
    (msbarF2Gluon c 0).moment 1 = c.tF / 3 := by
  let p := fun z : ℝ => c.tF * (8 * z * (1 - z) - 1)
  have hint : ∫ z in (0 : ℝ)..1, p z = c.tF / 3 := by
    calc
      _ = ∫ z in (0 : ℝ)..1, -c.tF + (8 * c.tF) * z + (-8 * c.tF) * z ^ 2 +
            0 * z ^ 3 := integral_congr fun z _ => by
        dsimp [p]
        ring
      _ = c.tF / 3 := by
        simpa only [Real.rpow_zero, mul_one] using
          (integral_cubic_mul_rpow (-c.tF) (8 * c.tF) (-8 * c.tF) 0
            (by norm_num : (-1 : ℝ) < 0)).trans (by ring)
  simp only [KernelForm.moment_def, sub_self, Real.rpow_zero, pairing_msbarF2Gluon, mul_one,
    msbarF2Gluon_regular, sub_zero]
  rw [integral_add (intervalIntegrable_pqg_regular_mul_log_sub_log c)
    ((by fun_prop : Continuous p).intervalIntegrable 0 1),
    integral_pqg_regular_mul_log_sub_log, zero_add, hint]

/-- The Mellin moment at `N = 1` is `T_F / 3` at the hard scale, with a shift
`-(2 T_F / 3) log (μ_F² / Q²)` at a general factorization scale. -/
theorem moment_msbarF2Gluon_one (t : ℝ) :
    (msbarF2Gluon c t).moment 1 = c.tF / 3 - t * (2 * c.tF / 3) := by
  have hP : (pqg c).moment 1 = 2 * c.tF / 3 := by
    rw [moment_pqg c (by norm_num : (0 : ℝ) < 1)]
    ring
  have hintP : IntervalIntegrable (pqg c).regular volume 0 1 := by
    rw [pqg_regular]
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  simp only [KernelForm.moment_def, sub_self, Real.rpow_zero] at hP ⊢
  rw [pairing_msbarF2Gluon_eq_sub c t _
    (by simpa using intervalIntegrable_msbarF2Gluon_regular c 0)
    (by simpa using hintP), hP]
  simpa only [KernelForm.moment_def, sub_self, Real.rpow_zero] using
    congrArg (fun y : ℝ => y - t * (2 * c.tF / 3)) (moment_msbarF2Gluon_zero_scale_one c)

end EpsilonEridani.QFT.Factorization.DIS
