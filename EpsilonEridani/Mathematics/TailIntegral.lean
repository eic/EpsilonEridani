/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals over a tail interval `[x, b]`

This module collects facts about the set integral `∫ y in Icc x b, h y` as a function of its
lower endpoint `x`, as used for densities on the momentum-fraction interval.

## Main results

- `setIntegral_Icc_comp_div_div`: the measure `dy / y` on `[x,1]` is invariant under
  `y ↦ x / y`, i.e. `∫_x^1 y⁻¹ • h (x / y) dy = ∫_x^1 y⁻¹ • h y dy` for `0 < x`;
  `setLIntegral_Icc_comp_div_div` is the same statement for lower integrals.
- `setIntegral_Icc_eq_setIntegral_comp_div_sub`, `integrableOn_Icc_iff_comp_div_sub`: the
  substitution `w = x / z - x` between `[ζ, 1 - x]` and `[x, x / (x + ζ)]`, for `0 < x` and `0 ≤ ζ`.
- `setLIntegral_Icc_ofReal_inv_mul_enorm_lt_top`: a function integrable on `[x, b]` with `0 < x`
  stays integrable against `dy / y` there, as a finite lower integral.
- `tendsto_setIntegral_Icc_nhdsLT`: the tail integral `∫ y in Icc x b, h y` tends to `0` as
  `x → b⁻`, for every `h`.

Nothing in this file is physics-specific.
-/

public section

open MeasureTheory Set Filter Topology ENNReal

namespace EpsilonEridani

/-- The inversion `y ↦ x / y` maps `[x,1]` onto itself, for `0 < x`. -/
private theorem image_div_Icc {x : ℝ} (hx : 0 < x) : (fun u => x / u) '' Icc x 1 = Icc x 1 := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨(le_div_iff₀ (hx.trans_le hu.1)).mpr (by nlinarith [hu.2]),
      (div_le_one (hx.trans_le hu.1)).mpr hu.1⟩
  · refine ⟨x / v, ⟨(le_div_iff₀ (hx.trans_le hv.1)).mpr (by nlinarith [hv.2]),
      (div_le_one (hx.trans_le hv.1)).mpr hv.1⟩, div_div_cancel₀ hx.ne'⟩

private theorem hasDerivWithinAt_div_Icc {x : ℝ} (hx : 0 < x) :
    ∀ u ∈ Icc x 1, HasDerivWithinAt (fun u => x / u) (-x / u ^ 2) (Icc x 1) u := fun u hu => by
  convert ((hasDerivAt_inv (hx.trans_le hu.1).ne').const_mul x).hasDerivWithinAt using 1
  · funext y
    exact div_eq_mul_inv x y
  · ring

private theorem injOn_div_Icc {x : ℝ} (hx : 0 < x) : InjOn (fun u => x / u) (Icc x 1) :=
  fun u _ v _ huv => by simpa [div_div_cancel₀ hx.ne'] using congrArg (x / ·) huv

/-- The measure `dy / y` on `[x,1]` is invariant under `y ↦ x / y`: for `0 < x`,
`∫_{[x,1]} y⁻¹ • h (x / y) dy = ∫_{[x,1]} y⁻¹ • h y dy`. -/
theorem setIntegral_Icc_comp_div_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) {x : ℝ} (hx : 0 < x) :
    ∫ y in Icc x 1, y⁻¹ • h (x / y) = ∫ y in Icc x 1, y⁻¹ • h y := by
  conv_rhs => rw [← image_div_Icc hx, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (hasDerivWithinAt_div_Icc hx) (injOn_div_Icc hx)]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu0 : 0 < u := hx.trans_le hu.1
  rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < x / u ^ 2), smul_smul]
  congr 1
  field_simp

/-- The measure `dy / y` on `[x,1]` is invariant under `y ↦ x / y`, for lower integrals: for
`0 < x` and `h : ℝ → ℝ≥0∞`, `∫⁻_{[x,1]} y⁻¹ h (x / y) dy = ∫⁻_{[x,1]} y⁻¹ h y dy`. -/
theorem setLIntegral_Icc_comp_div_div (h : ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Icc x 1, ENNReal.ofReal y⁻¹ * h (x / y) =
      ∫⁻ y in Icc x 1, ENNReal.ofReal y⁻¹ * h y := by
  conv_rhs => rw [← image_div_Icc hx, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (hasDerivWithinAt_div_Icc hx) (injOn_div_Icc hx)]
  refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu0 : 0 < u := hx.trans_le hu.1
  rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < x / u ^ 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- The map `z ↦ x / z - x` carries `[x, x / (x + ζ)]` onto `[ζ, 1 - x]`, for `0 < x`, `0 ≤ ζ`. -/
private theorem image_div_sub_Icc {x ζ : ℝ} (hx : 0 < x) (hζ : 0 ≤ ζ) :
    (fun z => x / z - x) '' Icc x (x / (x + ζ)) = Icc ζ (1 - x) := by
  have hxζ : 0 < x + ζ := by linarith
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hz0 : 0 < z := hx.trans_le hz
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hz0).2 (by rwa [mul_comm, ← le_div_iff₀ hxζ] : (x + ζ) * z ≤ x)
      linarith
    · have := (div_le_one hz0).2 hz
      linarith
  · rintro ⟨hw, hw'⟩
    have hxw : 0 < x + w := by linarith
    refine ⟨x / (x + w), ⟨?_, ?_⟩, ?_⟩
    · exact (le_div_iff₀ hxw).2 (by nlinarith)
    · exact div_le_div_of_nonneg_left hx.le hxζ (by linarith)
    · simp only [div_div_cancel₀ hx.ne']
      ring

private theorem hasDerivWithinAt_div_sub {x : ℝ} {s : Set ℝ} (hs : ∀ z ∈ s, 0 < z) :
    ∀ z ∈ s, HasDerivWithinAt (fun z => x / z - x) (-x / z ^ 2) s z := fun z hz => by
  simpa using ((hasDerivAt_const z x).fun_div (hasDerivAt_id z) (hs z hz).ne').sub_const x
    |>.hasDerivWithinAt

private theorem injOn_div_sub {x : ℝ} (hx : 0 < x) (s : Set ℝ) :
    InjOn (fun z => x / z - x) s := fun u _ v _ huv => by
  simpa [div_div_cancel₀ hx.ne'] using congrArg (x / ·) (sub_left_inj.1 huv)

/-- The substitution `w = x / z - x`: for `0 < x` and `0 ≤ ζ`,
`∫_{[ζ, 1 - x]} H w dw = ∫_{[x, x / (x + ζ)]} (x / z²) • H (x / z - x) dz`. -/
theorem setIntegral_Icc_eq_setIntegral_comp_div_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : ℝ → E) {x ζ : ℝ} (hx : 0 < x) (hζ : 0 ≤ ζ) :
    ∫ w in Icc ζ (1 - x), H w =
      ∫ z in Icc x (x / (x + ζ)), (x / z ^ 2) • H (x / z - x) := by
  have hpos : ∀ z ∈ Icc x (x / (x + ζ)), 0 < z := fun z hz => hx.trans_le hz.1
  rw [← image_div_sub_Icc hx hζ, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (hasDerivWithinAt_div_sub hpos) (injOn_div_sub hx _)]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have := hpos z hz
  rw [neg_div, abs_neg, abs_of_pos (by positivity)]

/-- Integrability under the substitution `w = x / z - x` of
`setIntegral_Icc_eq_setIntegral_comp_div_sub`. -/
theorem integrableOn_Icc_iff_comp_div_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E) {x ζ : ℝ} (hx : 0 < x) (hζ : 0 ≤ ζ) :
    IntegrableOn H (Icc ζ (1 - x)) ↔
      IntegrableOn (fun z => (x / z ^ 2) • H (x / z - x)) (Icc x (x / (x + ζ))) := by
  have hpos : ∀ z ∈ Icc x (x / (x + ζ)), 0 < z := fun z hz => hx.trans_le hz.1
  rw [← image_div_sub_Icc hx hζ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Icc (hasDerivWithinAt_div_sub hpos) (injOn_div_sub hx _)]
  refine integrableOn_congr_fun (fun z hz => ?_) measurableSet_Icc
  have := hpos z hz
  rw [neg_div, abs_neg, abs_of_pos (by positivity)]

/-- A function integrable on `[x, b]` with `0 < x` has finite lower integral against `dy / y`
there: `∫⁻_{[x,b]} y⁻¹ ‖h y‖ dy < ∞`, since `y⁻¹ ≤ x⁻¹` on `[x, b]`. -/
theorem setLIntegral_Icc_ofReal_inv_mul_enorm_lt_top {E : Type*} [NormedAddCommGroup E]
    {h : ℝ → E} {x b : ℝ} (hx : 0 < x) (hh : IntegrableOn h (Icc x b)) :
    ∫⁻ y in Icc x b, ENNReal.ofReal y⁻¹ * ‖h y‖ₑ < ⊤ :=
  calc ∫⁻ y in Icc x b, ENNReal.ofReal y⁻¹ * ‖h y‖ₑ
      ≤ ∫⁻ y in Icc x b, ENNReal.ofReal x⁻¹ * ‖h y‖ₑ :=
        setLIntegral_mono' measurableSet_Icc fun y hy => by
          gcongr
          exact hy.1
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2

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
