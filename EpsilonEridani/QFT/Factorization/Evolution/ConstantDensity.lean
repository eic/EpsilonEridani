/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The leading-order evolution of a constant density

A family of densities that takes one value `r ≠ 0` on `0 < x < 1`, the same for every parton
species, is not a solution of the leading-order evolution equation. At `0 < x < 1` the leading-order
kernels act on the constant density `1` as

* `(P_qq ⊗ 1)(x) = C_F (1/2 + x - log x + 2 log (1 - x))` (`convolve_pairing_pqq_one`);
* `(P_qg ⊗ 1)(x) = T_F (-log x - (1 - x)²)` (`convolve_pairing_pqg_one`).

The sum of the two is the rate at which a quark density equal to one, with a gluon density equal to
one, changes with the scale, up to the factor `αs / 2π`
(`dglapGenerator_loKernelMatrix_quark_of_eqOn_const`). For `C_F > 0` and `T_F ≥ 0` it is positive at
`x = 1 / 2`, where it equals `C_F (1 - log 2) + T_F (log 2 - 1/4)`.

The result separates the evolution of a density from that of a quotient of two densities. The
quotient of two equal solutions is one at every scale, so it is stationary; a family of densities
equal to one is not.

## Main results

* `convolve_plusOneMinus_one`: `([1 / (1 - z)]₊ ⊗ 1)(x) = log (1 - x) - log x`.
* `convolve_pairing_pqq_one`, `convolve_pairing_pqg_one`: the closed forms above.
* `dglapGenerator_loKernelMatrix_quark_of_eqOn_const`: the quark row of the leading-order generator
  on a family equal to `r` on `(0, 1)`.
* `not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const`: for `r ≠ 0` a
  family equal to `r` on `(0, 1)` near one scale does not solve the leading-order evolution
  equation.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution
open scoped Topology

/-- A momentum fraction in `[x, 1]`, for `0 < x < 1`, is not zero. -/
private theorem ne_zero_of_mem_uIcc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∀ z ∈ uIcc x 1, z ≠ 0 := fun z hz => by
  rw [uIcc_of_le hx.2.le] at hz
  exact (hx.1.trans_le hz.1).ne'

private theorem intervalIntegrable_inv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun z : ℝ => z⁻¹) volume x 1 :=
  (continuousOn_inv₀.mono (ne_zero_of_mem_uIcc hx)).intervalIntegrable

/-- **The plus distribution on a constant density.** At `0 < x < 1`,
`([1 / (1 - z)]₊ ⊗ 1)(x) = log (1 - x) - log x`. -/
theorem convolve_plusOneMinus_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    CoefficientFunctional.convolve plusOneMinus (fun _ => 1) x =
      Real.log (1 - x) - Real.log x := by
  -- Below `x` only the subtraction at `z = 1` contributes.
  have h1 : EqOn (fun z => (1 - z)⁻¹ * (mellinTestFunction (fun _ => 1) x z -
      mellinTestFunction (fun _ => 1) x 1)) (fun z => -(1 - z)⁻¹) (uIoo 0 x) := fun z hz => by
    rw [uIoo_of_le hx.1.le] at hz
    simp only [mellinTestFunction_of_lt _ hz.2, mellinTestFunction_one _ hx.2.le]
    ring
  -- Above `x` the singularity at `z = 1` cancels.
  have h2 : EqOn (fun z => (1 - z)⁻¹ * (mellinTestFunction (fun _ => 1) x z -
      mellinTestFunction (fun _ => 1) x 1)) (fun z => z⁻¹) (uIoo x 1) := fun z hz => by
    rw [uIoo_of_le hx.2.le] at hz
    have hz0 : z ≠ 0 := (hx.1.trans hz.1).ne'
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.2 hz.2.ne'
    simp only [mellinTestFunction_of_le _ hz.1.le, mellinTestFunction_one _ hx.2.le]
    field_simp
  have hi1 : IntervalIntegrable (fun z : ℝ => -(1 - z)⁻¹) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ((ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_).neg)
    rw [uIcc_of_le hx.1.le] at hz
    exact sub_ne_zero.2 (hz.2.trans_lt hx.2).ne'
  rw [CoefficientFunctional.convolve_def, plusOneMinus_def, plusFunctional_def,
    ← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_congr_uIoo h1).2 hi1)
    ((intervalIntegrable_congr_uIoo h2).2 (intervalIntegrable_inv hx)),
    intervalIntegral.integral_congr_uIoo h1, intervalIntegral.integral_congr_uIoo h2,
    intervalIntegral.integral_neg, integral_inv_of_pos hx.1 one_pos,
    intervalIntegral.integral_comp_sub_left (fun z => z⁻¹) 1, sub_zero,
    integral_inv_of_pos (sub_pos.2 hx.2) one_pos]
  simp only [one_div, Real.log_inv]
  ring

/-- **`P_qq` on a constant density.** At `0 < x < 1`,
`(P_qq ⊗ 1)(x) = C_F (1/2 + x - log x + 2 log (1 - x))`. -/
theorem convolve_pairing_pqq_one (c : ColorFactors) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    CoefficientFunctional.convolve (pqq c).pairing (fun _ => 1) x =
      c.cF * (1 / 2 + x - Real.log x + 2 * Real.log (1 - x)) := by
  have hreg : ∫ z in x..1, (pqq c).regular z / z = -c.cF * (1 - x - Real.log x) := by
    have h : EqOn (fun z => (pqq c).regular z / z) (fun z => -c.cF * (z⁻¹ + 1)) (uIcc x 1) :=
      fun z hz => by
        have := ne_zero_of_mem_uIcc hx z hz
        simp only [pqq_regular]
        field_simp
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_inv hx) intervalIntegrable_const,
      integral_inv_of_pos hx.1 one_pos]
    simp only [one_div, Real.log_inv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [KernelForm.convolve_pairing_of_mem _ _ (Ioo_subset_Ioc_self hx),
    mellinConv_apply_of_mem _ _ (Ioo_subset_Ioc_self hx), convolve_plusOneMinus_one hx,
    pqq_plusCoeff, pqq_deltaCoeff]
  simp only [mul_one, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.2.le, hreg]
  ring

/-- **`P_qg` on a constant density.** At `0 < x < 1`,
`(P_qg ⊗ 1)(x) = T_F (-log x - (1 - x)²)`. -/
theorem convolve_pairing_pqg_one (c : ColorFactors) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    CoefficientFunctional.convolve (pqg c).pairing (fun _ => 1) x =
      c.tF * (-Real.log x - (1 - x) ^ 2) := by
  have hreg : ∫ z in x..1, (pqg c).regular z / z = c.tF * (-Real.log x - (1 - x) ^ 2) := by
    have h : EqOn (fun z => (pqg c).regular z / z) (fun z => c.tF * (z⁻¹ + (2 * z - 2)))
        (uIcc x 1) := fun z hz => by
      have := ne_zero_of_mem_uIcc hx z hz
      simp only [pqg_regular]
      field_simp
      ring
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_inv hx)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_inv_of_pos hx.1 one_pos, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [one_div, Real.log_inv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [KernelForm.convolve_pairing_of_mem _ _ (Ioo_subset_Ioc_self hx),
    mellinConv_apply_of_mem _ _ (Ioo_subset_Ioc_self hx), pqg_plusCoeff, pqg_deltaCoeff]
  simp only [mul_one, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.2.le, hreg]
  ring

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]

/-- **The quark row of the leading-order generator on a constant family.** If every parton density
equals `r` on `(0, 1)`, the generator gives, at `0 < x < 1` and for every quark,
`r (C_F (1/2 + x - log x + 2 log (1 - x)) + T_F (-log x - (1 - x)²))`. -/
theorem dglapGenerator_loKernelMatrix_quark_of_eqOn_const (c : ColorFactors)
    {f : Species Flavor → ℝ → ℝ} {r : ℝ} (hf : ∀ s, EqOn (f s) (fun _ => r) (Ioo 0 1))
    (q : Flavor) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dglapGenerator (loKernelMatrix c) f (quark q) x =
      r * (c.cF * (1 / 2 + x - Real.log x + 2 * Real.log (1 - x)) +
        c.tF * (-Real.log x - (1 - x) ^ 2)) := by
  have h (P : KernelForm) (s : Species Flavor) :
      CoefficientFunctional.convolve P.pairing (f s) x =
        r * CoefficientFunctional.convolve P.pairing (fun _ => 1) x := by
    rw [P.convolve_pairing_congr_of_eqOn_Ioo (hf s) hx,
      ← CoefficientFunctional.convolve_const_mul_right (P.pairing_apply_smul r)]
    simp only [mul_one]
  rw [dglapGenerator_loKernelMatrix_quark, h, h, convolve_pairing_pqq_one c hx,
    convolve_pairing_pqg_one c hx, ← mul_add]

/-- **A constant family does not solve the leading-order evolution equation.** For `C_F > 0`,
`T_F ≥ 0`, at least one quark flavour and a coupling that is not zero at some scale, let a family of
parton densities equal one constant `r ≠ 0` near that scale, for every species and at every
`0 < x < 1`; how near may depend on the species and on `x`. The family is not a solution: the
right-hand side of the equation for a quark at `x = 1 / 2` is not zero at that scale. -/
theorem not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const
    [Nonempty Flavor] {c : ColorFactors} (hF : 0 < c.cF) (hT : 0 ≤ c.tF) {αs : RunningCoupling}
    {τ : ℝ} (hα : αs (Real.exp τ) ≠ 0) {f : Species Flavor → ℝ → ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : ∀ s, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ t in 𝓝 τ, f s x (Real.exp t) = r) :
    ¬ IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f := fun h => by
  obtain ⟨q⟩ := ‹Nonempty Flavor›
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hd := (h.hasDerivAt (quark q) (Ioo_subset_Ioc_self hx) τ).unique
    ((hasDerivAt_const τ r).congr_of_eventuallyEq (hf (quark q) _ hx))
  rw [dglapGeneratorRhsLogScale_def, dglapGenerator_loKernelMatrix_quark_of_eqOn_const c
    (fun s x hx => (hf s x hx).self_of_nhds) q hx, sub_half, one_div, Real.log_inv] at hd
  -- At `x = 1 / 2` the two channels are `C_F (1 - log 2)` and `T_F (log 2 - 1 / 4)`.
  have hpos : 0 < c.cF * (2⁻¹ + 2⁻¹ - -Real.log 2 + 2 * -Real.log 2) +
      c.tF * (- -Real.log 2 - 2⁻¹ ^ 2) :=
    add_pos_of_pos_of_nonneg (mul_pos hF (by linarith [Real.log_two_lt_d9]))
      (mul_nonneg hT (by linarith [Real.log_two_gt_d9]))
  exact mul_ne_zero (div_ne_zero hα (by positivity)) (mul_ne_zero hr hpos.ne') hd

end EpsilonEridani.QFT.Factorization.Evolution
