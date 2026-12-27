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

Let a quark density and the gluon density take one value `r ≠ 0` on `0 < x < 1`, near one scale at
which the coupling is not zero. For `C_F > 0` and `T_F ≥ 0`, a family of densities containing them
is not a solution of the leading-order evolution equation. At `0 < x < 1` the leading-order
kernels act on the constant density `1` as

* `(P_qq ⊗ 1)(x) = C_F (1/2 + x - log x + 2 log (1 - x))` (`convolve_pairing_pqq_one`);
* `(P_qg ⊗ 1)(x) = T_F (-log x - (1 - x)²)` (`convolve_pairing_pqg_one`).

The sum of the two is the rate at which a quark density equal to one, with a gluon density equal to
one, changes with the scale, up to the factor `αs / 2π`
(`dglapGenerator_loKernelMatrix_quark_of_eqOn_const`). For `C_F > 0` and `T_F ≥ 0` it is positive at
`x = 1 / 2`, where it equals `C_F (1 - log 2) + T_F (log 2 - 1/4)`.

The result separates the evolution of a density from that of a quotient of two densities. The
quotient of two equal solutions is one wherever they do not vanish, so it is stationary; under the
conditions above, a family of densities equal to one is not.

## Main results

* `convolve_pairing_pqq_one`, `convolve_pairing_pqg_one`: the closed forms above.
* `dglapGenerator_loKernelMatrix_quark_of_eqOn_const`: the quark row of the leading-order generator
  when the density of that quark and of the gluon equal `r` on `(0, 1)`.
* `not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const`: for `C_F > 0` and
  `T_F ≥ 0`, a family in which a quark and the gluon density equal `r ≠ 0` on `(0, 1)`, near one
  scale at which the coupling is not zero, does not solve the leading-order evolution equation.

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
      intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_inv (ne_zero_of_mem_uIcc hx) (by fun_prop))
        intervalIntegrable_const,
      integral_inv_of_pos hx.1 one_pos]
    simp only [one_div, Real.log_inv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [KernelForm.convolve_pairing_of_mem _ _ (Ioo_subset_Ioc_self hx),
    mellinConv_apply_of_mem _ _ (Ioo_subset_Ioc_self hx),
    CoefficientFunctional.convolve_plusOneMinus_one hx, pqq_plusCoeff, pqq_deltaCoeff]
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
      intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_inv (ne_zero_of_mem_uIcc hx) (by fun_prop))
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

/-- **The quark row of the leading-order generator on constant densities.** If the density of the
quark `q` and the gluon density equal `r` on `(0, 1)`, the generator gives for that quark, at
`0 < x < 1`, `r (C_F (1/2 + x - log x + 2 log (1 - x)) + T_F (-log x - (1 - x)²))`. -/
theorem dglapGenerator_loKernelMatrix_quark_of_eqOn_const (c : ColorFactors)
    {f : Species Flavor → ℝ → ℝ} {q : Flavor} {r : ℝ}
    (hq : EqOn (f (quark q)) (fun _ => r) (Ioo 0 1)) (hg : EqOn (f gluon) (fun _ => r) (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dglapGenerator (loKernelMatrix c) f (quark q) x =
      r * (c.cF * (1 / 2 + x - Real.log x + 2 * Real.log (1 - x)) +
        c.tF * (-Real.log x - (1 - x) ^ 2)) := by
  have h (P : KernelForm) {s : Species Flavor} (hs : EqOn (f s) (fun _ => r) (Ioo 0 1)) :
      CoefficientFunctional.convolve P.pairing (f s) x =
        r * CoefficientFunctional.convolve P.pairing (fun _ => 1) x := by
    rw [P.convolve_pairing_congr_of_eqOn_Ioo hs hx,
      ← CoefficientFunctional.convolve_const_mul_right (P.pairing_apply_smul r)]
    simp only [mul_one]
  rw [dglapGenerator_loKernelMatrix_quark, h _ hq, h _ hg, convolve_pairing_pqq_one c hx,
    convolve_pairing_pqg_one c hx, ← mul_add]

/-- **Constant densities do not solve the leading-order evolution equation.** For `C_F > 0`,
`T_F ≥ 0` and a coupling that is not zero at some scale, let the density of one quark and the gluon
density equal one constant `r ≠ 0` near that scale, at every `0 < x < 1`; how near may depend on
`x`. The family is not a solution: the right-hand side of the equation for that quark at `x = 1 / 2`
is not zero at that scale. -/
theorem not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const
    {c : ColorFactors} (hF : 0 < c.cF) (hT : 0 ≤ c.tF) {αs : RunningCoupling} {τ : ℝ}
    (hα : αs (Real.exp τ) ≠ 0) {f : Species Flavor → ℝ → ℝ → ℝ} {q : Flavor} {r : ℝ} (hr : r ≠ 0)
    (hq : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ t in 𝓝 τ, f (quark q) x (Real.exp t) = r)
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ t in 𝓝 τ, f gluon x (Real.exp t) = r) :
    ¬ IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f := fun h => by
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hd := (h.hasDerivAt (quark q) (Ioo_subset_Ioc_self hx) τ).unique
    ((hasDerivAt_const τ r).congr_of_eventuallyEq (hq _ hx))
  rw [dglapGeneratorRhsLogScale_def, dglapGenerator_loKernelMatrix_quark_of_eqOn_const c
    (fun x hx => (hq x hx).self_of_nhds) (fun x hx => (hg x hx).self_of_nhds) hx, sub_half,
    one_div, Real.log_inv] at hd
  -- At `x = 1 / 2` the two channels are `C_F (1 - log 2)` and `T_F (log 2 - 1 / 4)`.
  have hpos : 0 < c.cF * (2⁻¹ + 2⁻¹ - -Real.log 2 + 2 * -Real.log 2) +
      c.tF * (- -Real.log 2 - 2⁻¹ ^ 2) :=
    add_pos_of_pos_of_nonneg (mul_pos hF (by linarith [Real.log_two_lt_d9]))
      (mul_nonneg hT (by linarith [Real.log_two_gt_d9]))
  exact mul_ne_zero (div_ne_zero hα (by positivity)) (mul_ne_zero hr hpos.ne') hd

end EpsilonEridani.QFT.Factorization.Evolution
