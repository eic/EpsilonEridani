/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Basic
/-!

# Factorization Convolution Properties

This module provides reusable theorems for the convolution API, including integrability and
the integral formula for scaling kernels on the full output line.

-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

open MeasureTheory Set

lemma integrand_add_kernel (K1 K2 : Kernel) (f : ℝ → ℝ) (x z : ℝ) :
    integrand (fun x' z' => K1 x' z' + K2 x' z') f x z
      = integrand K1 f x z + integrand K2 f x z := by
  simp [integrand, add_mul]

lemma integrand_smul_kernel (c : ℝ) (K : Kernel) (f : ℝ → ℝ) (x z : ℝ) :
    integrand (fun x' z' => c * K x' z') f x z = c * integrand K f x z := by
  simp [integrand, mul_assoc]

lemma convolveAt_eq_of_kernel_eq
    (K K' : Kernel) (f : ℝ → ℝ) (x : ℝ)
    (hK : ∀ x z, K x z = K' x z) :
    convolveAt K f x = convolveAt K' f x := by
  apply convolveAt_congr K K' f f x
  intro z
  simp [integrand, hK]

/-- The kernel with scaling coefficient `C` and Jacobian `1/y`, for output fractions on `ℝ`. -/
def scalingKernel (C : ℝ → ℝ) : Kernel := fun x y => y⁻¹ * C (x / y)

/-- The scaling kernel evaluates its coefficient at the ratio of momentum fractions. -/
lemma scalingKernel_apply (C : ℝ → ℝ) (x y : ℝ) :
    scalingKernel C x y = y⁻¹ * C (x / y) := rfl

private theorem ae_pos_on_unitInterval :
    ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc 0 1), 0 < y := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hy => hy.1

/-- For a positive input fraction, integrating the scaling kernel in the output fraction
cancels its Jacobian and leaves the integral of the coefficient times the input weight. -/
theorem integral_scalingKernel_mul (C : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    ∫ x, scalingKernel C x y * a = (∫ u, C u) * a := by
  simp_rw [scalingKernel_apply]
  rw [integral_mul_const, integral_const_mul, Measure.integral_comp_div, abs_of_pos hy,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]

/-- The scaling convolution integrand is jointly integrable over `ℝ × [0,1]` when the
coefficient is integrable on `ℝ` and the input density is integrable on `[0,1]`. -/
theorem integrable_integrand_scalingKernel {C f : ℝ → ℝ} (hC : Integrable C)
    (hf : IntegrableOn f (Icc 0 1)) :
    Integrable (fun p : ℝ × ℝ => integrand (scalingKernel C) f p.1 p.2)
      (volume.prod (volume.restrict (Icc 0 1))) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hdiv : Measurable (fun p : ℝ × ℝ => p.1 / p.2) := by fun_prop
  -- Each positive input fraction dilates the output line and pulls back null sets to null sets.
  have hq : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 / p.2)
      (volume.prod ν) volume := by
    refine ⟨hdiv.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
    rw [Measure.map_apply hdiv hs]
    have hm := hdiv hs.compl
    simpa only [ae_iff, mem_compl_iff, not_not, preimage] using
      (Measure.ae_prod_iff_ae_ae hm).2 <| (Measure.ae_ae_comm hm).2 <| by
        filter_upwards [ae_pos_on_unitInterval] with y hy
        have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
          (inv_ne_zero hy.ne')
        simpa [div_eq_inv_mul, smul_eq_mul] using hscale.ae (ae_iff.mpr (by simpa using hnull) :
          ∀ᵐ u ∂(volume : Measure ℝ), u ∉ s)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => integrand (scalingKernel C) f p.1 p.2)
      (volume.prod ν) := by
    have hinv : Measurable (fun p : ℝ × ℝ => p.2⁻¹) := by fun_prop
    exact (hinv.aestronglyMeasurable.mul (hC.aestronglyMeasurable.comp_quasiMeasurePreserving
      hq)).mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_pos_on_unitInterval] with y hy
    simpa only [integrand, scalingKernel_apply, div_eq_inv_mul] using
      ((hC.comp_mul_left' (inv_ne_zero hy.ne')).const_mul y⁻¹).mul_const (f y)
  · refine (hf.norm.const_mul (∫ u, ‖C u‖)).congr ?_
    filter_upwards [ae_pos_on_unitInterval] with y hy
    simpa only [integrand, scalingKernel_apply, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hy.le)] using
      (integral_scalingKernel_mul (fun u => ‖C u‖) hy ‖f y‖).symm

/-- An integrable scaling coefficient and an input integrable on `[0,1]` give an integrable
convolution on the full output line. -/
theorem integrable_convolveAt_scalingKernel {C f : ℝ → ℝ} (hC : Integrable C)
    (hf : IntegrableOn f (Icc 0 1)) : Integrable (convolveAt (scalingKernel C) f) :=
  (integrable_integrand_scalingKernel hC hf).integral_prod_left

/-- The integral of a scaling convolution is the coefficient integral times the integral of
the input on `[0,1]`. -/
theorem integral_convolveAt_scalingKernel {C f : ℝ → ℝ} (hC : Integrable C)
    (hf : IntegrableOn f (Icc 0 1)) :
    ∫ x, convolveAt (scalingKernel C) f x = (∫ u, C u) * ∫ y in Icc 0 1, f y := by
  simp only [convolveAt]
  rw [integral_integral_swap (integrable_integrand_scalingKernel hC hf), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_on_unitInterval] with y hy
  exact integral_scalingKernel_mul C hy (f y)

end Convolution
end Factorization
end QFT
end EpsilonEridani
