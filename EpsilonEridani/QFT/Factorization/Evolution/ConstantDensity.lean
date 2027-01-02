/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The leading-order evolution of a constant density

Let a quark density and the gluon density take one value `r ≠ 0` on `1 / 2 ≤ x < 1` at one scale at
which the coupling is not zero, and let the quark density at `x = 1 / 2` keep this value at nearby
scales. For `C_F > 0` and `T_F ≥ 0`, a family of densities containing them is not a solution of the
leading-order evolution equation on any set of log scales that contains this scale and in which
derivatives there are unique, such as an interval of positive length. At `0 < x < 1` the
leading-order kernels act on the constant density `1` as

* `(P_qq ⊗ 1)(x) = C_F (1/2 + x - log x + 2 log (1 - x))` (`convolve_pairing_pqq_const_one`);
* `(P_qg ⊗ 1)(x) = T_F (-log x - (1 - x)²)` (`convolve_pairing_pqg_const_one`).

The sum of the two is the rate at which a quark density equal to one, with a gluon density equal to
one, changes with the scale, up to the factor `αs / 2π`
(`convolveKernelMatrix_loKernelMatrix_quark_of_eqOn_const`). For `C_F > 0` and `T_F ≥ 0` it is
positive at `x = 1 / 2`, where it equals `C_F (1 - log 2) + T_F (log 2 - 1/4)`.

The result separates the evolution of a density from that of a quotient of two densities. The
quotient of two equal solutions is one wherever they do not vanish, so it is stationary; under the
conditions above, a family of densities equal to one is not.

## Main results

* `convolve_pairing_pqq_const_one`, `convolve_pairing_pqg_const_one`: the closed forms above.
* `convolveKernelMatrix_loKernelMatrix_quark_of_eqOn_const`: the quark row of the leading-order
  generator at `x` when the density of that quark and of the gluon equal `r` on `[x, 1)`.
* `not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const`: for `C_F > 0` and
  `T_F ≥ 0`, a family in which a quark and the gluon density equal `r ≠ 0` on `[1 / 2, 1)` at one
  scale at which the coupling is not zero, the quark density at `x = 1 / 2` also at nearby scales,
  does not solve the leading-order evolution equation on a set of log scales with unique derivatives
  at that scale.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution
open scoped Topology

/-- **`P_qq` on a constant density.** At `0 < x < 1`,
`(P_qq ⊗ 1)(x) = C_F (1/2 + x - log x + 2 log (1 - x))`. -/
theorem convolve_pairing_pqq_const_one (c : ColorFactors) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    CoefficientFunctional.convolve (pqq c).pairing (fun _ => 1) x =
      c.cF * (1 / 2 + x - Real.log x + 2 * Real.log (1 - x)) := by
  have hreg : ∫ z in x..1, (pqq c).regular z / z = -c.cF * (1 - x - Real.log x) := by
    have h : EqOn (fun z => (pqq c).regular z / z) (fun z => -c.cF * (z⁻¹ + 1)) (uIcc x 1) :=
      fun z hz => by
        have : z ≠ 0 := ne_of_mem_of_not_mem hz (notMem_uIcc_of_lt hx.1 one_pos)
        simp only [pqq_regular]
        field_simp
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (intervalIntegrable_inv_iff.2 (.inr (notMem_uIcc_of_lt hx.1 one_pos)))
        intervalIntegrable_const,
      integral_inv_of_pos hx.1 one_pos]
    simp only [one_div, Real.log_inv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [KernelForm.convolve_pairing_const_one _ hx, hreg, pqq_plusCoeff, pqq_deltaCoeff]
  ring

/-- **`P_qg` on a constant density.** At `0 < x < 1`,
`(P_qg ⊗ 1)(x) = T_F (-log x - (1 - x)²)`. -/
theorem convolve_pairing_pqg_const_one (c : ColorFactors) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    CoefficientFunctional.convolve (pqg c).pairing (fun _ => 1) x =
      c.tF * (-Real.log x - (1 - x) ^ 2) := by
  have hreg : ∫ z in x..1, (pqg c).regular z / z = c.tF * (-Real.log x - (1 - x) ^ 2) := by
    have h : EqOn (fun z => (pqg c).regular z / z) (fun z => c.tF * (z⁻¹ + (2 * z - 2)))
        (uIcc x 1) := fun z hz => by
      have : z ≠ 0 := ne_of_mem_of_not_mem hz (notMem_uIcc_of_lt hx.1 one_pos)
      simp only [pqg_regular]
      field_simp
      ring
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (intervalIntegrable_inv_iff.2 (.inr (notMem_uIcc_of_lt hx.1 one_pos)))
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_inv_of_pos hx.1 one_pos, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [one_div, Real.log_inv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [KernelForm.convolve_pairing_const_one _ hx, hreg, pqg_plusCoeff, pqg_deltaCoeff, zero_mul,
    add_zero, add_zero]

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]

/-- **The quark row of the leading-order generator on constant densities.** At `0 < x < 1`,
if the density of the quark `q` and the gluon density equal `r` on `[x, 1)`, the generator gives for
that quark `r (C_F (1/2 + x - log x + 2 log (1 - x)) + T_F (-log x - (1 - x)²))`. -/
theorem convolveKernelMatrix_loKernelMatrix_quark_of_eqOn_const (c : ColorFactors)
    {f : Species Flavor → ℝ → ℝ} {q : Flavor} {r : ℝ}
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : EqOn (f (quark q)) (fun _ => r) (Ico x 1))
    (hg : EqOn (f gluon) (fun _ => r) (Ico x 1)) :
    convolveKernelMatrix (loKernelMatrix c) f (quark q) x =
      r * (c.cF * (1 / 2 + x - Real.log x + 2 * Real.log (1 - x)) +
        c.tF * (-Real.log x - (1 - x) ^ 2)) := by
  have h (P : KernelForm) {s : Species Flavor} (hs : EqOn (f s) (fun _ => r) (Ico x 1)) :
      CoefficientFunctional.convolve P.pairing (f s) x =
        r * CoefficientFunctional.convolve P.pairing (fun _ => 1) x := by
    rw [P.convolve_pairing_congr_of_eqOn_Ico hx hs,
      ← CoefficientFunctional.convolve_const_mul_right (P.pairing_apply_smul r)]
    simp only [mul_one]
  rw [convolveKernelMatrix_loKernelMatrix_quark, h _ hq, h _ hg,
    convolve_pairing_pqq_const_one c hx, convolve_pairing_pqg_const_one c hx, ← mul_add]

/-- **Constant densities do not solve the leading-order evolution equation.** For `C_F > 0`,
`T_F ≥ 0` and a coupling that is not zero at some scale, let the density of one quark and the gluon
density equal one constant `r ≠ 0` at that scale, at every `1 / 2 ≤ x < 1`, and let the quark
density at `x = 1 / 2` equal `r` at nearby scales as well. The family is not a solution on a set `T`
of log scales that contains this one and in which derivatives there are unique: the right-hand side
of the equation for that quark at `x = 1 / 2` is not zero at that scale. Every interval of positive
length containing the scale is such a set; at an isolated point of `T` the equation says
nothing. -/
theorem not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const
    {c : ColorFactors} (hF : 0 < c.cF) (hTF : 0 ≤ c.tF) {αs : RunningCoupling} {T : Set ℝ}
    {τ : ℝ} (hτ : τ ∈ T) (hT : UniqueDiffWithinAt ℝ T τ) (hα : αs (Real.exp τ) ≠ 0)
    {f : Species Flavor → ℝ → ℝ → ℝ} {q : Flavor} {r : ℝ} (hr : r ≠ 0)
    (hqτ : ∀ᶠ t in 𝓝[T] τ, f (quark q) (1 / 2) (Real.exp t) = r)
    (hq : EqOn (fun x => f (quark q) x (Real.exp τ)) (fun _ => r) (Ico (1 / 2) 1))
    (hg : EqOn (fun x => f gluon x (Real.exp τ)) (fun _ => r) (Ico (1 / 2) 1)) :
    ¬ IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f := fun h => by
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hd := hT.eq_deriv _ (h.hasDerivWithinAt (quark q) (Ioo_subset_Ioc_self hx) hτ)
    ((hasDerivWithinAt_const τ T r).congr_of_eventuallyEq_of_mem hqτ hτ)
  rw [dglapGeneratorRhsLogScale_def,
    convolveKernelMatrix_loKernelMatrix_quark_of_eqOn_const c hx hq hg, sub_half, one_div,
    Real.log_inv] at hd
  -- At `x = 1 / 2` the two channels are `C_F (1 - log 2)` and `T_F (log 2 - 1 / 4)`.
  have hpos : 0 < c.cF * (2⁻¹ + 2⁻¹ - -Real.log 2 + 2 * -Real.log 2) +
      c.tF * (- -Real.log 2 - 2⁻¹ ^ 2) :=
    add_pos_of_pos_of_nonneg (mul_pos hF (by linarith [Real.log_two_lt_d9]))
      (mul_nonneg hTF (by linarith [Real.log_two_gt_d9]))
  exact mul_ne_zero (div_ne_zero hα (by positivity)) (mul_ne_zero hr hpos.ne') hd

end EpsilonEridani.QFT.Factorization.Evolution
