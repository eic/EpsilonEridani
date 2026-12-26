/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Probability.Moments.ConvolutionPower
import EpsilonEridani.Mathematics.MeasureTheory.Function.L2Space.Extensions
import EpsilonEridani.Mathematics.MeasureTheory.Group.Convolution.IntegrableExtensions

/-!
# Second and fourth moments of the norm under convolution powers

Let `μ` be a probability measure on a real inner product space `E`, and let `S n` be the sum of `n`
independent vectors with law `μ`, so that `S n` has law `μ.convolutionPower n`. This file computes
the second moment of `‖S n‖` and, when `μ` has mean zero, the fourth:

* `E‖S n‖² = n E‖X‖² + n (n - 1) ‖E X‖²`;
* `E‖S n‖⁴ = n E‖X‖⁴ + n (n - 1) ((E‖X‖²)² + 2 E⟪X, Y⟫²)`, with `X`, `Y` independent of law `μ`.

The double integral `E⟪X, Y⟫² = ∫∫ ⟪x, y⟫² ∂μ ∂μ` is the squared Hilbert–Schmidt norm of the second
moment operator of `μ`, written without a choice of basis. The fourth moment follows by induction on
`n` from that of a convolution of two centred laws,
`MeasureTheory.Measure.integral_norm_pow_four_conv_of_integral_eq_zero`.

## Main results

* `MeasureTheory.Measure.integral_norm_sq_convolutionPower`: the second moment under a
  convolution power.
* `MeasureTheory.Measure.integral_sq_addMonoidHom_convolutionPower`: the second moment of an
  additive real observable under a convolution power.
* `MeasureTheory.Measure.integral_norm_pow_four_convolutionPower_of_integral_eq_zero`: the fourth
  moment under a convolution power of a centred law.

The second moment of a convolution is TauCeti's `MeasureTheory.Measure.integral_norm_sq_conv`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- The second moment of the norm under a convolution power: the sum of `n` independent vectors
with law `μ` has `E‖S n‖² = n E‖X‖² + n (n - 1) ‖E X‖²`. -/
theorem integral_norm_sq_convolutionPower (hμ : MemLp id 2 μ) (n : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂μ.convolutionPower n =
      n * ∫ x, ‖x‖ ^ 2 ∂μ + n * (n - 1) * ‖∫ x, x ∂μ‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [convolutionPower_succ, integral_norm_sq_conv (μ.memLp_id_convolutionPower hμ n) hμ, ih,
      integral_id_convolutionPower (hμ.integrable one_le_two), ← Nat.cast_smul_eq_nsmul ℝ,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    push_cast
    ring

/-- The second moment of an additive real observable `f` under a convolution power: the sum of `n`
independent variables with law `μ` has `E (f (S n))² = n E (f X)² + n (n - 1) (E (f X))²`. Only the
observed second moment needs to be finite. -/
theorem integral_sq_addMonoidHom_convolutionPower {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α →+ ℝ} (hf : Measurable f)
    (hμ : MemLp f 2 μ) (n : ℕ) :
    ∫ x, f x ^ 2 ∂μ.convolutionPower n =
      n * ∫ x, f x ^ 2 ∂μ + n * (n - 1) * (∫ x, f x ∂μ) ^ 2 := by
  have h := (μ.map f).integral_norm_sq_convolutionPower
    ((memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).2 hμ) n
  rw [← map_convolutionPower μ f hf, integral_map hf.aemeasurable (by fun_prop),
    integral_map hf.aemeasurable (by fun_prop), integral_map hf.aemeasurable (by fun_prop)] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The fourth moment of the norm under a convolution power of a centred law: the sum of `n`
independent centred vectors with law `μ` has
`E‖S n‖⁴ = n E‖X‖⁴ + n (n - 1) ((E‖X‖²)² + 2 E⟪X, Y⟫²)`. -/
theorem integral_norm_pow_four_convolutionPower_of_integral_eq_zero (hμ : MemLp id 4 μ)
    (hμ0 : ∫ x, x ∂μ = 0) (n : ℕ) :
    ∫ x, ‖x‖ ^ 4 ∂μ.convolutionPower n = n * ∫ x, ‖x‖ ^ 4 ∂μ +
      n * (n - 1) * ((∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 + 2 * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ) := by
  have hμ2 : MemLp id 2 μ := hμ.mono_exponent (by norm_num)
  have hμ1 : Integrable id μ := hμ2.integrable one_le_two
  have hinner (y : E) (n : ℕ) :
      ∫ x, ⟪y, x⟫ ^ 2 ∂μ.convolutionPower n = n * ∫ x, ⟪y, x⟫ ^ 2 ∂μ := by
    have hy0 : ∫ x, ⟪y, x⟫ ∂μ = 0 := by
      simpa only [id_eq, hμ0, inner_zero_right] using integral_inner (𝕜 := ℝ) hμ1 y
    have hy : MemLp (fun x ↦ ⟪y, x⟫) 2 μ := hμ2.const_inner y
    have h := integral_sq_addMonoidHom_convolutionPower (μ := μ)
      (f := (innerSL ℝ y).toLinearMap.toAddMonoidHom)
    simp only [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe, coe_innerSL_apply] at h
    simpa only [hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] using h (by fun_prop) hy n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := μ.memLp_id_convolutionPower hμ n
    have hinner_comm : ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ.convolutionPower n =
        n * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ := by
      rw [integral_integral_swap (by
        simpa [Function.uncurry_def] using
          (hn.mono_exponent (by norm_num)).integrable_norm_inner_sq_prod (𝕜 := ℝ) hμ2),
        ← integral_const_mul]
      simp only [← hinner, real_inner_comm]
    rw [convolutionPower_succ, integral_norm_pow_four_conv_of_integral_eq_zero hn hμ
      (by rw [integral_id_convolutionPower hμ1, hμ0, smul_zero]) hμ0, ih,
      integral_norm_sq_convolutionPower hμ2, hμ0, hinner_comm]
    push_cast
    simp only [norm_zero]
    ring

end MeasureTheory.Measure
