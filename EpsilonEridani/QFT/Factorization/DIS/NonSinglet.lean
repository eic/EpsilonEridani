/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.DIS.DiagrammaticHardKernel
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.LogPower
import EpsilonEridani.QFT.Factorization.Convolution.Strip
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.Dilogarithm

/-!
# The one-loop non-singlet coefficient for charged-current DIS

We use the massless MS-bar coefficient of the unweighted structure function `F₃`
at `μ_F = μ_R = Q`, in the expansion in `α_s / (4π)`. The coefficient is the sum
of an endpoint plus distribution, a regular kernel and a Dirac term. Its first
Mellin moment gives the perturbative correction to the Gross–Llewellyn Smith sum.

The coefficient follows Davies, Moch, Vermaseren and Vogt,
[*Non-singlet coefficient functions for charged-current DIS*][davies], equations (2.1)–(2.5).
The regular logarithm integral uses the radial representation of the dilogarithm
and its value at one in `TauCeti.Polylog`.

[davies]: https://pos.sissa.it/265/059/
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS

open CoefficientFunctional MeasureTheory Real Set intervalIntegral
open DiagrammaticHardKernel
open EpsilonEridani.QFT.Factorization.Convolution

/-- The common endpoint plus kernel in the colour-stripped one-loop charged-current quark
coefficients for `F₂` and `F₃`, corresponding to `4 D₁ - 3 D₀` in equations (2.3)–(2.5). -/
def msbarCCOneLoopPlusKernel (z : ℝ) : ℝ :=
  (4 * log (1 - z) - 3) / (1 - z)

/-- The regular part of the one-loop non-singlet `F₃` coefficient, with the colour factor
removed. The endpoints have no effect on its integral. -/
def msbarF3NonSingletRegular (z : ℝ) : ℝ :=
  4 + 2 * z - (2 + 2 * z) * log (1 - z) + (2 + 2 * z) * log z - 4 * (log z / (1 - z))

/-- The coefficient of `α_s / (4π)` in the massless MS-bar non-singlet `F₃` hard kernel,
common to the two charge combinations. The diagrammatic bridge applies the parity-odd
correction to the evaluated `F₂` coefficient at `μ_F = μ_R = Q`. -/
def msbarF3NonSingletOneLoop (cF : ℝ) : CoefficientFunctional :=
  chargedCurrentF3OneLoopCoefficient cF msbarCCOneLoopPlusKernel
    (fun z => 6 + 4 * z - 2 * (1 + z) * (log (1 - z) - log z) - 4 * (log z / (1 - z)))
    (-(9 + 2 * π ^ 2 / 3))

/-- The diagrammatic coefficient in plus, regular and delta form for Mellin convolution. -/
theorem msbarF3NonSingletOneLoop_eq (cF : ℝ) :
    msbarF3NonSingletOneLoop cF =
      cF • (plusFunctional msbarCCOneLoopPlusKernel + ofRegular msbarF3NonSingletRegular +
        deltaAtOne (-(9 + 2 * π ^ 2 / 3))) := by
  have hRegular : (fun z => 6 + 4 * z - 2 * (1 + z) * (log (1 - z) - log z) -
      4 * (log z / (1 - z)) - 2 * (1 + z)) = msbarF3NonSingletRegular := by
    funext z
    unfold msbarF3NonSingletRegular
    ring
  rw [msbarF3NonSingletOneLoop, chargedCurrentF3OneLoopCoefficient_def, hRegular]

/-- The one-loop coefficient paired with a test function, in plus, regular and delta form. -/
theorem msbarF3NonSingletOneLoop_apply (cF : ℝ) (φ : ℝ → ℝ) :
    msbarF3NonSingletOneLoop cF φ = cF *
      (plusFunctional msbarCCOneLoopPlusKernel φ + ofRegular msbarF3NonSingletRegular φ -
        (9 + 2 * π ^ 2 / 3) * φ 1) := by
  simp only [msbarF3NonSingletOneLoop_eq, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    deltaAtOne_apply]
  ring

/-- The regular kernel is integrable despite its logarithmic endpoints. -/
theorem intervalIntegrable_msbarF3NonSingletRegular :
    IntervalIntegrable msbarF3NonSingletRegular volume 0 1 := by
  have hpoly (a b : ℝ) : Continuous fun z : ℝ => a + b * z := by fun_prop
  have hlog := (intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul
    (hpoly 2 2).continuousOn
  have hlog₁ := intervalIntegrable_log_one_sub.continuousOn_mul (hpoly 2 2).continuousOn
  exact ((((hpoly 4 2).intervalIntegrable 0 1).sub hlog₁).add hlog).sub
    (intervalIntegrable_log_div_one_sub.const_mul 4)

/-- The regular part of the colour-stripped one-loop coefficient has first moment
`6 + 2 π² / 3`. -/
theorem integral_msbarF3NonSingletRegular :
    ∫ z in (0 : ℝ)..1, msbarF3NonSingletRegular z = 6 + 2 * π ^ 2 / 3 := by
  have hpoly (a b : ℝ) : Continuous fun z : ℝ => a + b * z := by fun_prop
  have hlog := (intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul
    (hpoly 2 2).continuousOn
  have hlog₁ := intervalIntegrable_log_one_sub.continuousOn_mul (hpoly 2 2).continuousOn
  have hlogz : (∫ z in (0 : ℝ)..1, z * log z) = -1 / 4 := by
    norm_num [TauCeti.integral_mul_log]
  have hlog0 : (∫ z in (0 : ℝ)..1, log z) = -1 := by simp [integral_log]
  have hz : (∫ z in (0 : ℝ)..1, z) = 1 / 2 := by simp
  have hlogzInt : IntervalIntegrable (fun z : ℝ => z * log z) volume 0 1 :=
    intervalIntegrable_log'.continuousOn_mul continuous_id.continuousOn
  have hr (a b : ℝ) : (∫ z in (0 : ℝ)..1, (a + b * z) * log z) = -a - b / 4 := by
    calc
      _ = ∫ z in (0 : ℝ)..1, a * log z + b * (z * log z) :=
        integral_congr fun z _ => by ring
      _ = _ := by
        rw [integral_add (intervalIntegrable_log'.const_mul a)
          (hlogzInt.const_mul b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlog0, hlogz]
        ring
  have hreflect : (∫ z in (0 : ℝ)..1, (2 + 2 * z) * log (1 - z)) =
      ∫ z in (0 : ℝ)..1, (4 + (-2) * z) * log z := by
    calc
      _ = ∫ z in (0 : ℝ)..1, (4 + (-2) * (1 - z)) * log (1 - z) :=
        integral_congr fun z _ => by ring
      _ = _ := by
        simpa using integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
          (fun z => (4 + (-2) * z) * log z) 1
  have hlinear : IntervalIntegrable (fun z : ℝ => 2 * z) volume 0 1 :=
    (hpoly 0 2 |>.intervalIntegrable 0 1).congr fun z _ => by simp
  simp only [msbarF3NonSingletRegular]
  rw [integral_sub ((((hpoly 4 2).intervalIntegrable 0 1).sub hlog₁).add hlog)
    (intervalIntegrable_log_div_one_sub.const_mul 4),
    integral_add (((hpoly 4 2).intervalIntegrable 0 1).sub hlog₁) hlog,
    integral_sub ((hpoly 4 2).intervalIntegrable 0 1) hlog₁,
    hreflect, hr, hr, intervalIntegral.integral_const_mul, integral_log_div_one_sub,
    integral_add (intervalIntegrable_const (c := (4 : ℝ))) hlinear,
    intervalIntegral.integral_const_mul, hz, intervalIntegral.integral_const]
  ring

/-- The first Mellin moment of the one-loop charged-current coefficient is `-3 C_F`.
The plus distribution annihilates the constant test function. -/
@[simp] theorem msbarF3NonSingletOneLoop_apply_one (cF : ℝ) :
    msbarF3NonSingletOneLoop cF (fun _ => 1) = -3 * cF := by
  rw [msbarF3NonSingletOneLoop_apply]
  simp only [mul_one, plusFunctional_const_right, zero_add, ofRegular_apply,
    integral_Icc_eq_integral_Ioc, ← integral_of_le zero_le_one, integral_msbarF3NonSingletRegular]
  ring

/-- The non-singlet `F₃` coefficient through first order in the strong coupling `αs`,
including the Born delta term. -/
def msbarF3NonSingletNLO (cF αs : ℝ) : CoefficientFunctional :=
  deltaAtOne 1 + (αs / (4 * π)) • msbarF3NonSingletOneLoop cF

/-- The truncated coefficient acts by Born evaluation plus the one-loop pairing. -/
@[simp] theorem msbarF3NonSingletNLO_apply (cF αs : ℝ) (φ : ℝ → ℝ) :
    msbarF3NonSingletNLO cF αs φ =
      φ 1 + (αs / (4 * π)) * msbarF3NonSingletOneLoop cF φ := by
  simp [msbarF3NonSingletNLO]

/-- At zero coupling the truncated coefficient reduces to the Born coefficient. -/
@[simp] theorem msbarF3NonSingletNLO_zero (cF : ℝ) :
    msbarF3NonSingletNLO cF 0 = deltaAtOne 1 := by simp [msbarF3NonSingletNLO]

/-- At Mellin index one, a density of the form `x ^ (-α) * g x` with `α < 1` and
Lipschitz `g` gives an absolutely convergent joint integral for the plus part. -/
theorem integrableOn_plusConvolveIntegrand_msbarCCOneLoopPlusKernel
    {f g : ℝ → ℝ} {α : ℝ} {L : NNReal} (hg : LipschitzOnWith L g (Ioc 0 1))
    (hfg : EqOn f (fun x => x ^ (-α) * g x) (Ioc 0 1)) (hα : α < 1) :
    IntegrableOn (plusConvolveIntegrand msbarCCOneLoopPlusKernel f 1) (Ioc 0 1 ×ˢ Ioc 0 1) := by
  refine integrableOn_plusConvolveIntegrand_of_rpow_neg_mul_lipschitzOnWith hg hfg
    (by simpa using hα) ?_
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((intervalIntegrable_log_one_sub.const_mul 4).sub
    (intervalIntegrable_const (c := (3 : ℝ))) |>.const_mul (1 + 1)).congr_uIoo ?_
  intro z hz
  have hz1 : z < 1 := (by simpa only [uIoo_of_le zero_le_one] using hz :
    z ∈ Ioo (0 : ℝ) 1).2
  simp [msbarCCOneLoopPlusKernel, sub_ne_zero.mpr hz1.ne']

/-- Taking the convergent first moment of the one-loop convolution multiplies the density's
first moment by the coefficient evaluated on the constant test function. -/
theorem integral_convolve_msbarF3NonSingletOneLoop (cF : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hplus : IntegrableOn (plusConvolveIntegrand msbarCCOneLoopPlusKernel f 1)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    IntervalIntegrable (convolve (msbarF3NonSingletOneLoop cF) f) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, convolve (msbarF3NonSingletOneLoop cF) f x) =
        msbarF3NonSingletOneLoop cF (fun _ => 1) * ∫ x in (0 : ℝ)..1, f x := by
  let plus := convolve (plusFunctional msbarCCOneLoopPlusKernel) f
  let regular := mellinConv msbarF3NonSingletRegular f
  have hfm := mellinDisConvergent_one_iff_intervalIntegrable.mpr hf
  have hregm := mellinDisConvergent_one_iff_intervalIntegrable.mpr
    intervalIntegrable_msbarF3NonSingletRegular
  have hp := mellinDisConvergent_one_iff_intervalIntegrable.mp
    (mellinDisConvergent_convolve_plusFunctional hplus)
  have hr := mellinDisConvergent_one_iff_intervalIntegrable.mp (hregm.mellinConv hfm)
  have hdp : (∫ x in (0 : ℝ)..1, plus x) = 0 := by
    have h := mellinDis_convolve_plusFunctional hfm hplus
    simp [mellinDis_def, integral_complex_ofReal] at h
    simpa only [plus, integral_of_le zero_le_one] using h
  have hdr : (∫ x in (0 : ℝ)..1, regular x) =
      (∫ z in (0 : ℝ)..1, msbarF3NonSingletRegular z) * ∫ x in (0 : ℝ)..1, f x := by
    simpa only [regular, pow_zero, one_mul, ← integral_of_le zero_le_one] using
      moment_mellinConv msbarF3NonSingletRegular f 0 (by simpa using hregm) (by simpa using hfm)
  have heq : EqOn (convolve (msbarF3NonSingletOneLoop cF) f)
      (fun x => cF * ((plus x + regular x) + (-(9 + 2 * π ^ 2 / 3) * f x)))
      (Ioc 0 1) := by
    intro x hx
    simp [plus, regular, msbarF3NonSingletOneLoop_eq, convolve_deltaAtOne _ _ hx.2,
      convolve_ofRegular_eq_mellinConv _ _ hx.1, mul_add]
  have hδ := hf.const_mul (-(9 + 2 * π ^ 2 / 3))
  have hi := ((hp.add hr).add hδ).const_mul cF
  rw [integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
    ← integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_add (hp.add hr) hδ,
    integral_add hp hr, intervalIntegral.integral_const_mul, hdp, hdr]
  refine ⟨hi.congr (by simpa only [uIoc_of_le zero_le_one] using heq.symm), ?_⟩
  simp only [msbarF3NonSingletOneLoop_apply, plusFunctional_const_right, zero_add,
    ofRegular_apply, mul_one, integral_Icc_eq_integral_Ioc, ← integral_of_le zero_le_one]
  ring

/-- The first moment through one loop multiplies the valence moment by
`1 - 3 C_F α_s / (4π)`. Absolute convergence requires the nonsinglet density to be
integrable and the plus convolution to satisfy its joint integrability condition. -/
theorem integral_convolve_msbarF3NonSingletNLO (cF αs : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hplus : IntegrableOn (plusConvolveIntegrand msbarCCOneLoopPlusKernel f 1)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    IntervalIntegrable (convolve (msbarF3NonSingletNLO cF αs) f) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, convolve (msbarF3NonSingletNLO cF αs) f x) =
        (1 - 3 * cF * αs / (4 * π)) * ∫ x in (0 : ℝ)..1, f x := by
  obtain ⟨hi, h⟩ := integral_convolve_msbarF3NonSingletOneLoop cF hf hplus
  have heq : EqOn (convolve (msbarF3NonSingletNLO cF αs) f)
      (fun x => f x + (αs / (4 * π)) * convolve (msbarF3NonSingletOneLoop cF) f x)
      (Ioc 0 1) := by
    intro x hx
    simp [msbarF3NonSingletNLO, convolve_deltaAtOne 1 f hx.2]
  have hscaled := hi.const_mul (αs / (4 * π))
  refine ⟨(hf.add hscaled).congr (by simpa only [uIoc_of_le zero_le_one] using heq.symm), ?_⟩
  rw [integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
    ← integral_of_le zero_le_one, integral_add hf hscaled, intervalIntegral.integral_const_mul, h,
    msbarF3NonSingletOneLoop_apply_one]
  ring

end EpsilonEridani.QFT.Factorization.DIS
