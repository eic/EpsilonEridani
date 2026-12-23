/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.PositiveDefinite.FourierAtom
import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import PhyslibAlpha.Mathematics.Fourier.Integral

/-!
# Laplacian of a Fourier integral at the origin

The zero-separation specialization of `FourierIntegral.laplacian_fourierInvIntegral` from
PhyslibAlpha, expressed in the forward Fourier convention by reflecting the density.
The subtracted real Fourier integral then has curvature proportional to the second moment.
-/

public section

open MeasureTheory InnerProductSpace TauCeti
open scoped FourierTransform Laplacian RealInnerProductSpace Real ContDiff

namespace EpsilonEridani

/-- At the origin, the Laplacian of the Fourier transform is the integral of the density
weighted by the Fourier symbol `-4π²‖q‖²`, provided its first two moments are finite. -/
theorem laplacian_fourier_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hm : AEStronglyMeasurable f volume)
    (hi : ∀ k : ℕ, k ≤ 2 → Integrable (fun q => ‖q‖ ^ k * ‖f q‖)) :
    Δ (𝓕 f) 0 = ∫ q, (-((2 * π) ^ 2 * ‖q‖ ^ 2 : ℝ) : ℂ) • f q := by
  have hrep : (𝓕 f) = fun y => ∫ q : E, (𝐞 ⟪q, y⟫_ℝ : ℂ) • f (-q) := by
    funext y
    simp [FourierIntegral.fourierInvIntegral_eq_fourier]
  have h := FourierIntegral.laplacian_fourierInvIntegral (h := fun q => f (-q))
    (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
    (fun k hk => by simpa using (hi k hk).comp_neg) 0
  simp only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_smul] at h
  rw [← integral_neg_eq_self (fun q => (-((2 * π) ^ 2 * ‖q‖ ^ 2 : ℝ) : ℂ) • f (-q))] at h
  rw [hrep]
  simpa using h

/-- The Laplacian at zero separation of the subtracted Fourier integral of any real density
with integrable moments of orders zero through two is `4π²` times its second moment. -/
theorem laplacian_integral_mul_one_sub_fourierAtom_re_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : ∀ k : ℕ, k ≤ 2 → Integrable (fun q => ‖q‖ ^ k * f q)) :
    Δ (fun r => ∫ q, f q * (1 - (fourierAtom r q).re)) 0 =
      4 * Real.pi ^ 2 * ∫ q, ‖q‖ ^ 2 * f q := by
  have h₀ : Integrable f := by simpa using hf 0 (by decide)
  have hm (k : ℕ) (hk : k ≤ 2) : Integrable (fun q => ‖q‖ ^ k * ‖(f q : ℂ)‖) := by
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Complex.norm_real] using (hf k hk).norm
  have hc : ContDiff ℝ 2 (𝓕 (fun q => (f q : ℂ))) :=
    Real.contDiff_fourier fun k hk => hm k (by exact_mod_cast hk)
  have hrep : (fun r => ∫ q, f q * (1 - (fourierAtom r q).re)) =
      (fun _ => ∫ q, f q) - Complex.reCLM ∘ 𝓕 (fun q => (f q : ℂ)) :=
    funext (integral_mul_one_sub_fourierAtom_re_eq_sub_fourier h₀)
  rw [hrep, ContDiffAt.laplacian_sub contDiffAt_const (Complex.reCLM.contDiff.comp hc).contDiffAt,
    hc.contDiffAt.laplacian_CLM_comp_left]
  simp only [laplacian_const, Pi.zero_apply, zero_sub, Function.comp_apply, Complex.reCLM_apply,
    laplacian_fourier_zero h₀.ofReal.aestronglyMeasurable hm]
  have heq : (fun q => (-((2 * Real.pi) ^ 2 * ‖q‖ ^ 2 : ℝ) : ℂ) • (f q : ℂ)) =
      fun q => ((-((2 * Real.pi) ^ 2 * (‖q‖ ^ 2 * f q)) : ℝ) : ℂ) := by
    ext q
    simp [smul_eq_mul, mul_assoc]
  rw [heq, integral_complex_ofReal, Complex.ofReal_re, integral_neg, neg_neg, integral_const_mul]
  ring

end EpsilonEridani
