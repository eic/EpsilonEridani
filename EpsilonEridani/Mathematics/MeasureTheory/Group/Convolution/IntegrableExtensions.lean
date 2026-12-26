/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Integrable
import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Function.L2Space.Extensions

/-!
# Extensions to `TauCeti.MeasureTheory.Group.Convolution.Integrable`

* `MeasureTheory.Measure.integral_norm_pow_four_conv_of_integral_eq_zero`: the fourth moment of
  the norm under a convolution of centred probability measures on a real inner product space,
  `E‖X + Y‖⁴ = E‖X‖⁴ + E‖Y‖⁴ + 2 E‖X‖² E‖Y‖² + 4 E⟪X, Y⟫²`.

The second moment is TauCeti's `MeasureTheory.Measure.integral_norm_sq_conv`.
-/

public section

open MeasureTheory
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
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 4) (μ.prod ν) := (hpowμ 4 le_rfl).comp_fst ν
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 4) (μ.prod ν) := (hpowν 4 le_rfl).comp_snd μ
  have h3 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) (μ.prod ν) :=
    (hpowμ 2 (by norm_num)).mul_prod (hpowν 2 (by norm_num))
  have h4 : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫ ^ 2) (μ.prod ν) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (hμ.mono_exponent (by norm_num)).integrable_norm_inner_sq_prod (𝕜 := ℝ)
        (hν.mono_exponent (by norm_num))
  -- The two terms of odd degree in each vector vanish: they are integrals of `⟪‖x‖² • x, y⟫` and
  -- `⟪x, ‖y‖² • y⟫`, which factor through the mean of a centred vector.
  have hcube {ρ : Measure E} [IsProbabilityMeasure ρ] (hρ : MemLp id 4 ρ) :
      Integrable (fun x ↦ ‖x‖ ^ 2 • x) ρ := by
    refine (hρ.mono_exponent (p := (3 : ℕ)) (by norm_num)).integrable_norm_pow'.mono' (by fun_prop)
      (.of_forall fun x ↦ le_of_eq ?_)
    rw [norm_smul, norm_pow, norm_norm, id_eq]
    ring
  have hμ1 : Integrable (fun x ↦ x) μ := hμ.integrable (by norm_num)
  have hν1 : Integrable (fun y ↦ y) ν := hν.integrable (by norm_num)
  have hbound : ∃ C, ∀ x y : E, ‖⟪x, y⟫‖ ≤ C * ‖x‖ * ‖y‖ :=
    ⟨1, fun x y ↦ by simpa only [one_mul] using norm_inner_le_norm x y⟩
  have h5 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 * ⟪p.1, p.2⟫) (μ.prod ν) := by
    simpa only [real_inner_smul_left] using (hcube hμ).op_fst_snd continuous_inner hbound hν1
  have h6 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 * ⟪p.1, p.2⟫) (μ.prod ν) := by
    simpa only [real_inner_smul_right] using hμ1.op_fst_snd continuous_inner hbound (hcube hν)
  have h5' : ∫ p, ‖p.1‖ ^ 2 * ⟪p.1, p.2⟫ ∂(μ.prod ν) = 0 := by
    simp only [← real_inner_smul_left]
    exact (integral_prod_bilin (innerSL ℝ) (hcube hμ) hν1).trans (by rw [hν0, map_zero])
  have h6' : ∫ p, ‖p.2‖ ^ 2 * ⟪p.1, p.2⟫ ∂(μ.prod ν) = 0 := by
    simp only [← real_inner_smul_right]
    exact (integral_prod_bilin (innerSL ℝ) hμ1 (hcube hν)).trans (by
      rw [hμ0, map_zero, zero_apply])
  -- The integrals of the other four terms.
  have h1' : ∫ p, ‖p.1‖ ^ 4 ∂(μ.prod ν) = ∫ x, ‖x‖ ^ 4 ∂μ := by
    simp [integral_fun_fst (fun x : E ↦ ‖x‖ ^ 4)]
  have h2' : ∫ p, ‖p.2‖ ^ 4 ∂(μ.prod ν) = ∫ y, ‖y‖ ^ 4 ∂ν := by
    simp [integral_fun_snd (fun y : E ↦ ‖y‖ ^ 4)]
  have h3' : ∫ p, ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ∂(μ.prod ν) = (∫ x, ‖x‖ ^ 2 ∂μ) * ∫ y, ‖y‖ ^ 2 ∂ν :=
    integral_prod_mul (fun x : E ↦ ‖x‖ ^ 2) (fun y : E ↦ ‖y‖ ^ 2)
  have h4' : ∫ p, ⟪p.1, p.2⟫ ^ 2 ∂(μ.prod ν) = ∫ x, ∫ y, ⟪x, y⟫ ^ 2 ∂ν ∂μ := integral_prod _ h4
  calc ∫ z, ‖z‖ ^ 4 ∂(μ ∗ ν) = ∫ p, ‖p.1 + p.2‖ ^ 4 ∂(μ.prod ν) :=
        integral_map (by fun_prop) (by fun_prop)
    _ = ∫ p, ‖p.1‖ ^ 4 ∂(μ.prod ν) + ∫ p, ‖p.2‖ ^ 4 ∂(μ.prod ν) +
          2 * ∫ p, ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ∂(μ.prod ν) + 4 * ∫ p, ⟪p.1, p.2⟫ ^ 2 ∂(μ.prod ν) +
          4 * ∫ p, ‖p.1‖ ^ 2 * ⟪p.1, p.2⟫ ∂(μ.prod ν) +
          4 * ∫ p, ‖p.2‖ ^ 2 * ⟪p.1, p.2⟫ ∂(μ.prod ν) := by
      simp (disch := fun_prop) only [EpsilonEridani.norm_add_pow_four_real, integral_add,
        integral_const_mul]
    _ = _ := by rw [h1', h2', h3', h4', h5', h6', mul_zero, add_zero, add_zero]

end MeasureTheory.Measure
