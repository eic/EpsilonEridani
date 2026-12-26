/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extensions to `Mathlib.MeasureTheory.Function.L2Space`

* `MeasureTheory.MemLp.integral_norm_sq_eq_zero_iff`: a square-integrable function has vanishing
  mean squared norm exactly when it vanishes almost everywhere.
* `MeasureTheory.MemLp.integral_norm_sub_sq_eq_zero_iff`: two square-integrable functions have
  vanishing mean squared distance exactly when they agree almost everywhere.
* `MeasureTheory.MemLp.integrable_inner_sq_prod`: the squared inner product `⟪f x, g y⟫²` of two
  square-integrable functions of independent variables is integrable.
* `MeasureTheory.MemLp.sq_integral_norm_sq_le_finrank_mul_integral_integral_inner_sq`: for a
  square-integrable function with values in a real inner product space of dimension `d`,
  `(∫ ‖f‖²)² ≤ d ∫∫ ⟪f x, f y⟫²`. This is the Welch bound with integrals in place of finite sums;
  the finite version is TauCeti's
  `TauCeti.sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq`.

## References

* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform.
  Theory 20 (1974), 397–399.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {α F : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {f g : α → F}

/-- A square-integrable function has `∫ ‖f‖² dμ = 0` if and only if it vanishes almost
everywhere. -/
theorem MemLp.integral_norm_sq_eq_zero_iff (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)]
  exact Filter.eventually_congr (.of_forall fun x ↦ by simp)

/-- Two square-integrable functions have `∫ ‖f - g‖² dμ = 0` if and only if they agree almost
everywhere. -/
theorem MemLp.integral_norm_sub_sq_eq_zero_iff (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x - g x‖ ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] g := by
  rw [← sub_ae_eq_zero]
  exact (hf.sub hg).integral_norm_sq_eq_zero_iff

/-- For square-integrable functions `f` and `g` with values in a real inner product space, the
squared inner product `⟪f x, g y⟫²` is integrable for the product measure. -/
theorem MemLp.integrable_inner_sq_prod {α β E : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [SFinite ν] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : α → E} {g : β → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    Integrable (fun p : α × β ↦ ⟪f p.1, g p.2⟫ ^ 2) (μ.prod ν) := by
  refine ((hf.integrable_norm_pow two_ne_zero).mul_prod (hg.integrable_norm_pow two_ne_zero)).mono'
    ((hf.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd).pow 2)
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- **The Welch bound for integrals.** A square-integrable function `f` with values in a real inner
product space of dimension `d` satisfies `(∫ ‖f x‖² ∂μ)² ≤ d ∫∫ ⟪f x, f y⟫² ∂μ ∂μ`. The left side is
the squared trace, and the double integral the squared Hilbert–Schmidt norm, of the second moment
operator `u ↦ ∫ ⟪u, f x⟫ • f x ∂μ`. -/
theorem MemLp.sq_integral_norm_sq_le_finrank_mul_integral_integral_inner_sq {α E : Type*}
    {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) ^ 2 ≤ finrank ℝ E * ∫ x, ∫ y, ⟪f x, f y⟫ ^ 2 ∂μ ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hcoord (u : E) : MemLp (fun x ↦ ⟪u, f x⟫) 2 μ := hf.const_inner u
  -- `v i` is the image of `b i` under the second moment operator of `f`.
  have hvi (i) : Integrable (fun x ↦ ⟪b i, f x⟫ • f x) μ :=
    memLp_one_iff_integrable.1 ((hcoord (b i)).smul hf)
  let v (i) : E := ∫ x, ⟪b i, f x⟫ • f x ∂μ
  have hv (i) (u : E) : ⟪u, v i⟫ = ∫ x, ⟪b i, f x⟫ * ⟪u, f x⟫ ∂μ := by
    rw [← integral_inner (hvi i)]
    simp only [real_inner_smul_right]
  -- The second moment is the trace of the operator.
  have htrace : ∫ x, ‖f x‖ ^ 2 ∂μ = ∑ i, ⟪b i, v i⟫ := by
    simp only [hv]
    rw [← integral_finsetSum _ fun i _ ↦ by
      exact (hcoord (b i)).integrable_mul (hcoord (b i))]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, sq_abs, ← sq] using (b.sum_sq_norm_inner_right (f x)).symm)
  -- The iterated integral is its squared Hilbert–Schmidt norm.
  have hhs : ∫ x, ∫ y, ⟪f x, f y⟫ ^ 2 ∂μ ∂μ = ∑ i, ‖v i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, hv]
    rw [← integral_finsetSum _ fun i _ ↦ by
      exact (hcoord (b i)).integrable_mul (hcoord (v i))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [real_inner_comm (f x) (v _), hv, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ by
      exact ((hcoord (b i)).integrable_mul (hcoord (f x))).const_mul _]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [← b.sum_inner_mul_inner (f x) (f y)]
    simp only [real_inner_comm (f x), sq]
  rw [htrace, hhs]
  calc (∑ i, ⟪b i, v i⟫) ^ 2 ≤ finrank ℝ E * ∑ i, ⟪b i, v i⟫ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := .univ) (f := fun i ↦ ⟪b i, v i⟫)
    _ ≤ finrank ℝ E * ∑ i, ‖v i‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (b i) (v i)) 2

end MeasureTheory
