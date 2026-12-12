/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals over a tail interval `[x, b]`

This module collects facts about the set integral `∫ y in Icc x b, h y` as a function of its
lower endpoint `x`, as used for densities on the momentum-fraction interval.

## Main results

- `setIntegral_Icc_comp_div_div`: the measure `dy / y` on `[x,1]` is invariant under
  `y ↦ x / y`, i.e. `∫_x^1 y⁻¹ • h (x / y) dy = ∫_x^1 y⁻¹ • h y dy` for `0 < x`.
- `setIntegral_Icc_comp_mul_left`: linear rescaling of a set integral over a closed interval,
  `∫_{[u a, u b]} F y dy = u • ∫_{[a,b]} F (u v) dv` for `0 < u`.
- `tendsto_setIntegral_Icc_nhdsLT`: the tail integral `∫ y in Icc x b, h y` tends to `0` as
  `x → b⁻`, for every `h`.

Nothing in this file is physics-specific.
-/

public section

open MeasureTheory Set Filter Topology

namespace EpsilonEridani

/-- The measure `dy / y` on `[x,1]` is invariant under `y ↦ x / y`: for `0 < x`,
`∫_{[x,1]} y⁻¹ • h (x / y) dy = ∫_{[x,1]} y⁻¹ • h y dy`. -/
theorem setIntegral_Icc_comp_div_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) {x : ℝ} (hx : 0 < x) :
    ∫ y in Icc x 1, y⁻¹ • h (x / y) = ∫ y in Icc x 1, y⁻¹ • h y := by
  have himage : (fun u => x / u) '' Icc x 1 = Icc x 1 := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨(le_div_iff₀ (hx.trans_le hu.1)).mpr (by nlinarith [hu.2]),
        (div_le_one (hx.trans_le hu.1)).mpr hu.1⟩
    · refine ⟨x / v, ⟨(le_div_iff₀ (hx.trans_le hv.1)).mpr (by nlinarith [hv.2]),
        (div_le_one (hx.trans_le hv.1)).mpr hv.1⟩, div_div_cancel₀ hx.ne'⟩
  have hderiv : ∀ u ∈ Icc x 1,
      HasDerivWithinAt (fun u => x / u) (-x / u ^ 2) (Icc x 1) u := fun u hu => by
    convert ((hasDerivAt_inv (hx.trans_le hu.1).ne').const_mul x).hasDerivWithinAt using 1
    · funext y
      exact div_eq_mul_inv x y
    · ring
  have hinj : InjOn (fun u => x / u) (Icc x 1) := fun u _ v _ huv => by
    simpa [div_div_cancel₀ hx.ne'] using congrArg (x / ·) huv
  conv_rhs =>
    rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu0 : 0 < u := hx.trans_le hu.1
  rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < x / u ^ 2), smul_smul]
  congr 1
  field_simp

/-- **Linear rescaling of a set integral over a closed interval**: for `0 < u`,
`∫_{[u a, u b]} F y dy = u • ∫_{[a,b]} F (u v) dv`. This is the `[a, b]` case of Mathlib's
`MeasureTheory.Measure.setIntegral_comp_smul_of_pos`. -/
theorem setIntegral_Icc_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    ∫ y in Icc (u * a) (u * b), F y = u • ∫ v in Icc a b, F (u * v) := by
  have h := Measure.setIntegral_comp_smul_of_pos volume F (Icc a b) hu
  simp only [smul_eq_mul, Module.finrank_self, pow_one,
    LinearOrderedField.smul_Icc hu] at h
  rw [h, smul_inv_smul₀ hu.ne']

/-- The tail integral `∫ y in Icc x b, h y` tends to `0` as `x` tends to `b` from the left, for
every `h`. -/
theorem tendsto_setIntegral_Icc_nhdsLT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (b : ℝ) :
    Tendsto (fun x => ∫ y in Icc x b, h y) (𝓝[<] b) (𝓝 0) := by
  by_cases hint : ∃ a < b, IntegrableOn h (Icc a b)
  · obtain ⟨a, hab, hint⟩ := hint
    have hcont := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (by rwa [uIcc_of_le hab.le] : IntegrableOn h (uIcc a b))
    have htends := (hcont b right_mem_uIcc).tendsto.mono_left
      (nhdsWithin_le_of_mem (by rw [uIcc_of_le hab.le]; exact Icc_mem_nhdsLT hab))
    rw [intervalIntegral.integral_same] at htends
    refine htends.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < b) => ?_)
    rw [intervalIntegral.integral_of_le hx.le]
    exact integral_Icc_eq_integral_Ioc.symm
  · simp only [not_exists, not_and] at hint
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < b) => ?_)
    exact (integral_undef (hint x hx)).symm

end EpsilonEridani
