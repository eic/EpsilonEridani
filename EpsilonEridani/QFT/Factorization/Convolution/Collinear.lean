/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Properties
/-!

# Collinear convolution kernels

The general integral operator `convolveAt K f x = ∫_{[0,1]} K x z * f z dz` of
`EpsilonEridani.QFT.Factorization.Convolution.Basic` becomes the *collinear* (Mellin) convolution of
collinear factorization,
```
(C ⊗ f) (x) = ∫_x^1 (dz / z) * C (x / z) * f z,
```
exactly when the kernel has the scaling form `K x z = z⁻¹ * C (x / z)` on the support `x ≤ z`,
`0 < z`, and vanishes elsewhere. This module isolates that class of kernels.

The unrestricted scaling kernel also describes convolutions with output on the full real line.

`convolveAt` is deliberately *not* redefined: the general operator is needed for kernels that do
not scale (DVCS convolutions, detector response matrices), and every linearity lemma already
proved for `convolveAt` applies verbatim to the collinear specialization.

## Conventions

- The support condition is `x ≤ z` together with `0 < z`; the `z⁻¹` Jacobian is part of the
  kernel, not of the measure. This is the convention in which the Mellin transform factorizes
  (see `EpsilonEridani.QFT.Factorization.Convolution.Algebra`): the substitution `x = z * u` in the
  transform consumes exactly this `z⁻¹`.
- The kernel is an honest function `ℝ → ℝ → ℝ`, so only *integrable* coefficient functions are
  described. Physical splitting kernels carry `1 / (1 - z)` endpoint singularities regulated by
  plus-distributions; those are not objects of type `ℝ → ℝ` and are out of scope here. A
  distributional kernel type is a separate development.

## Table of contents

- The unrestricted scaling kernel
- A. The collinear kernel
- B. Values and support
- C. Linearity in the coefficient function
- D. The convolution in collinear form

-/

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

public section

open MeasureTheory Set

/-!

## The unrestricted scaling kernel

-/

/-- The kernel with scaling coefficient `C` and Jacobian `1/y`, for output fractions on `ℝ`. -/
def scalingKernel (C : ℝ → ℝ) : Kernel := fun x y => y⁻¹ * C (x / y)

/-- The scaling kernel evaluates its coefficient at the ratio of momentum fractions. -/
@[simp]
lemma scalingKernel_apply (C : ℝ → ℝ) (x y : ℝ) :
    scalingKernel C x y = y⁻¹ * C (x / y) := (rfl)

/-- The scaling kernel of the zero coefficient function is the zero kernel. -/
@[simp]
lemma scalingKernel_zero : scalingKernel (fun _ => 0) = fun _ _ => (0 : ℝ) := by
  funext x y
  simp only [scalingKernel_apply, mul_zero]

/-- The scaling kernel is additive in its coefficient function. -/
lemma scalingKernel_add (C₁ C₂ : ℝ → ℝ) (x y : ℝ) :
    scalingKernel (fun u => C₁ u + C₂ u) x y = scalingKernel C₁ x y + scalingKernel C₂ x y := by
  simp only [scalingKernel_apply, mul_add]

/-- The scaling kernel is homogeneous in its coefficient function. -/
lemma scalingKernel_const_mul (c : ℝ) (C : ℝ → ℝ) (x y : ℝ) :
    scalingKernel (fun u => c * C u) x y = c * scalingKernel C x y := by
  simp only [scalingKernel_apply, mul_left_comm]

/-- The scaling convolution of the zero coefficient function vanishes. -/
lemma convolveAt_scalingKernel_zero (f : ℝ → ℝ) (x : ℝ) :
    convolveAt (scalingKernel (fun _ => 0)) f x = 0 := by
  simpa only [scalingKernel_zero] using convolveAt_zero_kernel f x

private theorem ae_pos_on_unitInterval :
    ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc 0 1), 0 < y := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hy => hy.1

private theorem quasiMeasurePreserving_div_restrict_Icc :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 / p.2)
      (volume.prod (volume.restrict (Icc 0 1))) volume := by
  refine QuasiMeasurePreserving.prod_of_left (Measurable.aemeasurable (by fun_prop)) ?_
  filter_upwards [ae_pos_on_unitInterval] with y hy
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hy.ne')

/-- For a positive input fraction, integrating the scaling kernel in the output fraction
cancels its Jacobian and leaves the integral of the coefficient. -/
theorem integral_scalingKernel (C : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x, scalingKernel C x y = ∫ u, C u := by
  simp_rw [scalingKernel_apply]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hy,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]

/-- The scaling convolution integrand is jointly integrable over `ℝ × [0,1]` when the
coefficient is integrable on `ℝ` and the input density is integrable on `[0,1]`. -/
theorem integrable_integrand_scalingKernel {C f : ℝ → ℝ} (hC : Integrable C)
    (hf : IntegrableOn f (Icc 0 1)) :
    Integrable (fun p : ℝ × ℝ => integrand (scalingKernel C) f p.1 p.2)
      (volume.prod (volume.restrict (Icc 0 1))) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => integrand (scalingKernel C) f p.1 p.2)
      (volume.prod ν) := by
    have hinv : Measurable (fun p : ℝ × ℝ => p.2⁻¹) := by fun_prop
    have hcoeff := hC.aestronglyMeasurable.comp_quasiMeasurePreserving
      quasiMeasurePreserving_div_restrict_Icc
    exact (hinv.aestronglyMeasurable.mul hcoeff).mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_pos_on_unitInterval] with y hy
    simpa only [integrand, scalingKernel_apply, div_eq_inv_mul] using
      ((hC.comp_mul_left' (inv_ne_zero hy.ne')).const_mul y⁻¹).mul_const (f y)
  · refine (hf.norm.const_mul (∫ u, ‖C u‖)).congr ?_
    filter_upwards [ae_pos_on_unitInterval] with y hy
    symm
    simp only [integrand, scalingKernel_apply, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hy.le), integral_mul_const]
    rw [← integral_scalingKernel (fun u => ‖C u‖) hy]
    simp only [scalingKernel_apply]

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
  simp only [integrand, integral_mul_const, integral_scalingKernel C hy]

end

@[expose] public section

/-!

## A. The collinear kernel

-/

/-- The collinear (scaling) kernel generated by a coefficient function `C`:
`collinearKernel C x z = z⁻¹ * C (x / z)` on the physical support `x ≤ z` and `0 < z`, and `0`
elsewhere. The factor `z⁻¹` is the Jacobian of the collinear convolution
`(C ⊗ f) (x) = ∫_x^1 (dz / z) * C (x / z) * f z`. -/
def collinearKernel (C : ℝ → ℝ) : Kernel :=
  fun x z => if x ≤ z ∧ 0 < z then z⁻¹ * C (x / z) else 0

/-- A kernel `K` is collinear with coefficient function `C` when it agrees pointwise with
`collinearKernel C`. Stated as a predicate so that downstream files can quantify over "the
kernel has scaling form" without committing to a particular representative. -/
def IsCollinearKernel (K : Kernel) (C : ℝ → ℝ) : Prop :=
  ∀ x z, K x z = collinearKernel C x z

/-- The collinear kernel of `C` is collinear with coefficient function `C`. -/
lemma isCollinearKernel_collinearKernel (C : ℝ → ℝ) :
    IsCollinearKernel (collinearKernel C) C := fun _ _ => rfl

/-!

## B. Values and support

-/

/-- Defining equation of `collinearKernel`. -/
lemma collinearKernel_apply (C : ℝ → ℝ) (x z : ℝ) :
    collinearKernel C x z = if x ≤ z ∧ 0 < z then z⁻¹ * C (x / z) else 0 := rfl

/-- Inside the physical region `0 < z`, `x ≤ z` the collinear kernel is `z⁻¹ * C (x / z)`. -/
lemma collinearKernel_of_mem (C : ℝ → ℝ) {x z : ℝ} (hz : 0 < z) (hxz : x ≤ z) :
    collinearKernel C x z = z⁻¹ * C (x / z) := by
  rw [collinearKernel_apply, ite_eq_left ⟨hxz, hz⟩]

/-- The collinear kernel vanishes above the diagonal: no momentum fraction larger than `z` can
be reached from a parton of fraction `z`. -/
lemma collinearKernel_of_lt (C : ℝ → ℝ) {x z : ℝ} (hzx : z < x) :
    collinearKernel C x z = 0 := by
  refine (collinearKernel_apply C x z).trans (ite_eq_right ?_)
  exact fun h => absurd h.1 (not_le.mpr hzx)

/-- The collinear kernel vanishes for non-positive `z`. -/
lemma collinearKernel_of_nonpos (C : ℝ → ℝ) {x z : ℝ} (hz : z ≤ 0) :
    collinearKernel C x z = 0 := by
  refine (collinearKernel_apply C x z).trans (ite_eq_right ?_)
  exact fun h => absurd h.2 (not_lt.mpr hz)

/-!

## C. Linearity in the coefficient function

-/

/-- The collinear kernel of the zero coefficient function is the zero kernel. -/
lemma collinearKernel_zero : collinearKernel (fun _ => 0) = fun _ _ => (0 : ℝ) := by
  funext x z
  simp [collinearKernel]

/-- The collinear kernel is additive in its coefficient function. -/
lemma collinearKernel_add (C₁ C₂ : ℝ → ℝ) (x z : ℝ) :
    collinearKernel (fun u => C₁ u + C₂ u) x z
      = collinearKernel C₁ x z + collinearKernel C₂ x z := by
  simp only [collinearKernel]
  split_ifs with h
  · rw [mul_add]
  · rw [add_zero]

/-- The collinear kernel is homogeneous in its coefficient function. -/
lemma collinearKernel_const_mul (c : ℝ) (C : ℝ → ℝ) (x z : ℝ) :
    collinearKernel (fun u => c * C u) x z = c * collinearKernel C x z := by
  simp only [collinearKernel]
  split_ifs with h
  · ring
  · rw [mul_zero]

/-!

## D. The convolution in collinear form

-/

/-- The convolution may be taken over `(0,1]` rather than `[0,1]`: the endpoint `0` is a null
set for the Lebesgue measure. Stated for a general kernel because it is the form in which the
Mellin transform, whose `x ^ (N - 1)` weight is singular at `0`, consumes the convolution. -/
lemma convolveAt_eq_integral_Ioc (K : Kernel) (f : ℝ → ℝ) (x : ℝ) :
    convolveAt K f x = ∫ z in Set.Ioc (0 : ℝ) 1, integrand K f x z := by
  rw [convolveAt]
  -- Confirmed against the pinned mathlib source (read-only under /opt/lake/builds, not
  -- compiled): `MeasureTheory.integral_Icc_eq_integral_Ioc` at
  -- Mathlib/MeasureTheory/Integral/Bochner/Set.lean, requiring `[NullSingletonClass μ]`,
  -- which `Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean` supplies for `volume : Measure ℝ`
  -- as `nullSingletonClass_volume`. Both names and the instance path are verified by reading
  -- source; the term itself is not compiler-checked (no elaborator available here).
  exact MeasureTheory.integral_Icc_eq_integral_Ioc

/-- Explicit collinear form of the convolution:
`(C ⊗ f) (x) = ∫_{(0,1]} 1_{x ≤ z} * z⁻¹ * C (x / z) * f z dz`, i.e. `∫_x^1 (dz / z) C (x / z) f z`
once the indicator is absorbed into the domain. -/
lemma convolveAt_collinearKernel_eq (C f : ℝ → ℝ) (x : ℝ) :
    convolveAt (collinearKernel C) f x
      = ∫ z in Set.Ioc (0 : ℝ) 1, if x ≤ z then z⁻¹ * C (x / z) * f z else 0 := by
  rw [convolveAt_eq_integral_Ioc]
  -- Confirmed against the pinned mathlib source: `MeasureTheory.setIntegral_congr_fun
  -- (hs : MeasurableSet s) (h : EqOn f g s) : ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ`
  -- (Mathlib/MeasureTheory/Integral/Bochner/Set.lean). Term not compiler-checked.
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun z hz => ?_)
  simp only [integrand, collinearKernel, hz.1, and_true, ite_mul, zero_mul]

/-- Outside the physical region the collinear convolution vanishes: for `1 < x` there is no
`z ∈ (0,1]` with `x ≤ z`. -/
lemma convolveAt_collinearKernel_eq_zero_of_one_lt (C f : ℝ → ℝ) {x : ℝ} (hx : 1 < x) :
    convolveAt (collinearKernel C) f x = 0 := by
  rw [convolveAt_eq_integral_Ioc]
  have h : (∫ z in Set.Ioc (0 : ℝ) 1, integrand (collinearKernel C) f x z)
      = ∫ _z in Set.Ioc (0 : ℝ) 1, (0 : ℝ) := by
    -- Same confirmed setIntegral_congr_fun as convolveAt_collinearKernel_eq above.
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun z hz => ?_)
    rw [integrand, collinearKernel_of_lt C (lt_of_le_of_lt hz.2 hx), zero_mul]
  rw [h, MeasureTheory.integral_zero]

/-- A kernel of collinear form may be replaced by the canonical representative inside the
convolution, so that all collinear results apply to it. -/
lemma IsCollinearKernel.convolveAt_eq {K : Kernel} {C : ℝ → ℝ}
    (h : IsCollinearKernel K C) (f : ℝ → ℝ) (x : ℝ) :
    convolveAt K f x = convolveAt (collinearKernel C) f x :=
  convolveAt_eq_of_kernel_eq K (collinearKernel C) f x h

/-- The collinear convolution of the zero coefficient function vanishes. -/
lemma convolveAt_collinearKernel_zero (f : ℝ → ℝ) (x : ℝ) :
    convolveAt (collinearKernel (fun _ => 0)) f x = 0 := by
  rw [collinearKernel_zero]
  exact convolveAt_zero_kernel f x

end

public section

/-- The collinear convolution is the full-line scaling convolution of the coefficient
truncated to ratios at most one. -/
theorem convolveAt_collinearKernel_eq_scalingKernel (C f : ℝ → ℝ) (x : ℝ) :
    convolveAt (collinearKernel C) f x =
      convolveAt (scalingKernel ((Set.Iic 1).indicator C)) f x := by
  rw [convolveAt_eq_integral_Ioc, convolveAt_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  have hle : x / z ≤ 1 ↔ x ≤ z := by rw [div_le_iff₀ hz.1, one_mul]
  simp only [integrand, collinearKernel_apply, hz.1, and_true, scalingKernel_apply,
    Set.indicator_apply, Set.mem_Iic, hle, mul_ite, mul_zero]

end

end Convolution
end Factorization
end QFT
end EpsilonEridani
