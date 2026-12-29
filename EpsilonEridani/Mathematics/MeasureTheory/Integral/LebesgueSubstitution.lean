/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Dynamics.Billiard.ConvexTable.PhaseMeasure
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Substitutions onto the unit interval in lower Lebesgue integrals

Two changes of variables that write an integral over `(0, 1)` in another variable: the rescaling
`y = t / c` with `t ∈ (0, c]`, and `y = (1 + cos θ) / 2` with the polar angle `θ ∈ (0, π)`. In
the two-body kinematics of a massless pair, `y` is the fraction of the plus component carried by the
first momentum, and `θ` is the polar angle of that momentum in the centre-of-mass frame, measured
from the axis along which the plus component is taken. For massless beams along that axis and
`c = s`, the variable `t` is minus the invariant momentum transfer from the beam along the negative
axis to the first momentum. The scattering angle with respect to that beam is `π - θ`, so that
`t = 0` in the forward direction `θ = π`.

The first substitution is TauCeti's affine scaling law
`MeasureTheory.Measure.setLIntegral_comp_add_smul`; the second combines it with TauCeti's
`TauCeti.measurePreserving_cos_sinAngleMeasure`, the substitution `v = cos θ`.

## Main statements

* `EpsilonEridani.setLIntegral_Ioo_zero_one_eq_setLIntegral_Ioc`: the substitution `y = t / c`.
* `EpsilonEridani.setLIntegral_sin_mul_comp_one_add_cos_div_two`: the substitution
  `y = (1 + cos θ) / 2`.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set Real
open scoped ENNReal

/-- The substitution `y = t / c` from `y ∈ (0, 1)` to `t ∈ (0, c]`. -/
theorem setLIntegral_Ioo_zero_one_eq_setLIntegral_Ioc {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (0 : ℝ) 1, h y = ∫⁻ t in Ioc 0 c, ENNReal.ofReal (1 / c) * h (t / c) := by
  have hpre : (fun t : ℝ => 0 + c⁻¹ • t) ⁻¹' Ioo 0 1 = Ioo 0 c := by
    ext t
    simp [hc]
  have h' := Measure.setLIntegral_comp_add_smul volume h 0 (inv_ne_zero hc.ne') (Ioo 0 1)
  rw [hpre, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h'
  simp only [zero_add, smul_eq_mul, ← div_eq_inv_mul, Module.finrank_self, pow_one, inv_inv,
    abs_of_pos hc] at h'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h', ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hc.ne', ENNReal.ofReal_one, one_mul]

/-- The substitution `y = (1 + cos θ) / 2` from the polar angle `θ ∈ (0, π)` to `y ∈ (0, 1)`. -/
theorem setLIntegral_sin_mul_comp_one_add_cos_div_two {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) * f ((1 + cos θ) / 2) =
      2 * ∫⁻ y in Ioo (0 : ℝ) 1, f y := by
  have hpre : (fun v : ℝ => 1 / 2 + (1 / 2 : ℝ) • v) ⁻¹' Ioo 0 1 = Ioo (-1) 1 := by
    ext v
    simp only [mem_preimage, mem_Ioo, smul_eq_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h := Measure.setLIntegral_comp_add_smul volume f (1 / 2) (r := 1 / 2) (by norm_num) (Ioo 0 1)
  rw [hpre] at h
  rw [← TauCeti.lintegral_sinAngleMeasure fun θ => f ((1 + cos θ) / 2),
    TauCeti.measurePreserving_cos_sinAngleMeasure.lintegral_comp
      (f := fun v => f ((1 + v) / 2)) (by fun_prop)]
  simpa [div_eq_inv_mul, mul_add] using h

end EpsilonEridani
