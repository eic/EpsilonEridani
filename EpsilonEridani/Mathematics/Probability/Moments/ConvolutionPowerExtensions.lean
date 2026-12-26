/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Probability.Moments.ConvolutionPower
import EpsilonEridani.Mathematics.MeasureTheory.Function.L2Space.Extensions
import TauCeti.MeasureTheory.Group.Convolution.Integrable

/-!
# Second and fourth moments of the norm under convolution powers

Let `μ` be a probability measure on a real inner product space `E`, and let `S n` be the sum of `n`
independent vectors with law `μ`, so that `S n` has law `μ.convolutionPower n`. This file computes
the second moment of `‖S n‖` and, when `μ` has mean zero, the fourth:

* `E‖S n‖² = n E‖X‖² + n (n - 1) ‖E X‖²`;
* `E‖S n‖⁴ = n E‖X‖⁴ + n (n - 1) ((E‖X‖²)² + 2 E⟪X, Y⟫²)`, with `X`, `Y` independent of law `μ`.

The double integral `E⟪X, Y⟫² = ∫∫ ⟪x, y⟫² ∂μ ∂μ` is the squared Hilbert–Schmidt norm of the second
moment operator of `μ`, written without a choice of basis. The fourth moment follows from the
fourth moment of the norm of a sum of two independent centred vectors,
`E‖X + Y‖⁴ = E‖X‖⁴ + E‖Y‖⁴ + 2 E‖X‖² E‖Y‖² + 4 E⟪X, Y⟫²`, by induction on `n`.

## Main results

* `MeasureTheory.Measure.integral_norm_pow_four_conv_of_integral_eq_zero`: the fourth moment of
  the norm under a convolution of centred laws.
* `MeasureTheory.Measure.integral_norm_sq_convolutionPower`: the second moment under a
  convolution power.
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
  {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The fourth moment of the norm under a convolution of centred probability measures with finite
fourth moments: `E‖X + Y‖⁴ = E‖X‖⁴ + E‖Y‖⁴ + 2 E‖X‖² E‖Y‖² + 4 E⟪X, Y⟫²` for independent `X ∼ μ`
and `Y ∼ ν` with `E X = 0` and `E Y = 0`. -/
theorem integral_norm_pow_four_conv_of_integral_eq_zero (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν)
    (hμ0 : ∫ x, x ∂μ = 0) (hν0 : ∫ y, y ∂ν = 0) :
    ∫ z, ‖z‖ ^ 4 ∂(μ ∗ ν) = ∫ x, ‖x‖ ^ 4 ∂μ + ∫ y, ‖y‖ ^ 4 ∂ν +
      2 * ((∫ x, ‖x‖ ^ 2 ∂μ) * ∫ y, ‖y‖ ^ 2 ∂ν) + 4 * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂ν ∂μ := by
  have hpowμ (k : ℕ) (hk : k ≤ 4) : Integrable (fun x ↦ ‖x‖ ^ k) μ :=
    (hμ.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow'
  have hpowν (k : ℕ) (hk : k ≤ 4) : Integrable (fun y ↦ ‖y‖ ^ k) ν :=
    (hν.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow'
  have hμ1 : Integrable (fun x ↦ x) μ := hμ.integrable (by norm_num)
  have hν1 : Integrable (fun y ↦ y) ν := hν.integrable (by norm_num)
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 4) (μ.prod ν) := (hpowμ 4 le_rfl).comp_fst ν
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 4) (μ.prod ν) := (hpowν 4 le_rfl).comp_snd μ
  have h3 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) (μ.prod ν) :=
    (hpowμ 2 (by norm_num)).mul_prod (hpowν 2 (by norm_num))
  have h4 : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫ ^ 2) (μ.prod ν) :=
    (hμ.mono_exponent (by norm_num)).integrable_inner_sq_prod (hν.mono_exponent (by norm_num))
  have h5 : Integrable (fun p : E × E ↦ ⟪‖p.1‖ ^ 2 • p.1, p.2⟫) (μ.prod ν) := by
    refine ((hpowμ 3 (by norm_num)).mul_prod (hpowν 1 (by norm_num))).mono' (by fun_prop)
      (.of_forall fun p ↦ (norm_inner_le_norm _ _).trans_eq ?_)
    rw [norm_smul, norm_pow, norm_norm]
    ring
  have h6 : Integrable (fun p : E × E ↦ ⟪p.1, ‖p.2‖ ^ 2 • p.2⟫) (μ.prod ν) := by
    refine ((hpowμ 1 (by norm_num)).mul_prod (hpowν 3 (by norm_num))).mono' (by fun_prop)
      (.of_forall fun p ↦ (norm_inner_le_norm _ _).trans_eq ?_)
    rw [norm_smul, norm_pow, norm_norm]
    ring
  -- The two terms that are linear in one of the vectors vanish because that vector is centred.
  have h5' : ∫ p, ⟪‖p.1‖ ^ 2 • p.1, p.2⟫ ∂(μ.prod ν) = 0 := by
    rw [integral_prod _ h5]
    simp [integral_inner hν1, hν0]
  have h6' : ∫ p, ⟪p.1, ‖p.2‖ ^ 2 • p.2⟫ ∂(μ.prod ν) = 0 := by
    rw [integral_prod_symm _ h6]
    simp only [real_inner_comm (‖_‖ ^ 2 • _), integral_inner hμ1, hμ0, inner_zero_right,
      integral_zero]
  have hexp (p : E × E) : ‖p.1 + p.2‖ ^ 4 = ‖p.1‖ ^ 4 + ‖p.2‖ ^ 4 +
      2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) + 4 * ⟪p.1, p.2⟫ ^ 2 + 4 * ⟪‖p.1‖ ^ 2 • p.1, p.2⟫ +
      4 * ⟪p.1, ‖p.2‖ ^ 2 • p.2⟫ := by
    rw [show ‖p.1 + p.2‖ ^ 4 = (‖p.1 + p.2‖ ^ 2) ^ 2 by ring, norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hexp]
  rw [integral_add (by fun_prop) (h6.const_mul 4), integral_add (by fun_prop) (h5.const_mul 4),
    integral_add (by fun_prop) (h4.const_mul 4), integral_add (by fun_prop) (h3.const_mul 2),
    integral_add h1 h2, integral_fun_fst (fun x : E ↦ ‖x‖ ^ 4),
    integral_fun_snd (fun y : E ↦ ‖y‖ ^ 4), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, h5', h6',
    integral_prod_mul (fun x : E ↦ ‖x‖ ^ 2) (fun y : E ↦ ‖y‖ ^ 2), integral_prod _ h4]
  simp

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

/-- The fourth moment of the norm under a convolution power of a centred law: the sum of `n`
independent centred vectors with law `μ` has
`E‖S n‖⁴ = n E‖X‖⁴ + n (n - 1) ((E‖X‖²)² + 2 E⟪X, Y⟫²)`. -/
theorem integral_norm_pow_four_convolutionPower_of_integral_eq_zero (hμ : MemLp id 4 μ)
    (hμ0 : ∫ x, x ∂μ = 0) (n : ℕ) :
    ∫ x, ‖x‖ ^ 4 ∂μ.convolutionPower n = n * ∫ x, ‖x‖ ^ 4 ∂μ +
      n * (n - 1) * ((∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 + 2 * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ) := by
  have hμ2 : MemLp id 2 μ := hμ.mono_exponent (by norm_num)
  have hμ1 : Integrable id μ := hμ2.integrable one_le_two
  -- For fixed `y`, the centred real variable `⟪y, S n⟫` has second moment `n E⟪y, X⟫²`.
  have hinner (y : E) (n : ℕ) :
      ∫ x, ⟪y, x⟫ ^ 2 ∂μ.convolutionPower n = n * ∫ x, ⟪y, x⟫ ^ 2 ∂μ := by
    have hvar (ρ : Measure E) (hρ : Integrable id ρ) (h0 : ∫ x, x ∂ρ = 0) :
        Var[innerSL ℝ y; ρ] = ∫ x, ⟪y, x⟫ ^ 2 ∂ρ := by
      rw [variance_of_integral_eq_zero (by fun_prop)]
      · simp only [innerSL_apply_apply]
      · simpa only [innerSL_apply_apply, id_eq, h0, inner_zero_right] using
          integral_inner (𝕜 := ℝ) hρ y
    have h := variance_addMonoidHom_convolutionPower (μ := μ)
      (innerSL ℝ y).toLinearMap.toAddMonoidHom (innerSL ℝ y).continuous.measurable
      (hμ2.continuousLinearMap_comp (innerSL ℝ y)) n
    rw [← hvar μ hμ1 hμ0, ← hvar _ (integrable_id_convolutionPower hμ1 n)
      (by rw [integral_id_convolutionPower hμ1, hμ0, smul_zero])]
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := μ.memLp_id_convolutionPower hμ n
    have hinner_comm : ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ.convolutionPower n =
        n * ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂μ ∂μ := by
      rw [integral_integral_swap ((hn.mono_exponent (by norm_num)).integrable_inner_sq_prod hμ2),
        ← integral_const_mul]
      simp only [← hinner, real_inner_comm]
    rw [convolutionPower_succ, integral_norm_pow_four_conv_of_integral_eq_zero hn hμ
      (by rw [integral_id_convolutionPower hμ1, hμ0, smul_zero]) hμ0, ih,
      integral_norm_sq_convolutionPower hμ2, hμ0, hinner_comm]
    push_cast
    simp only [norm_zero]
    ring

end MeasureTheory.Measure
