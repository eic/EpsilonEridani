/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.UpperHalfPlane.Cpow
import TauCeti.Analysis.Complex.UpperLogContinuity

/-!
# Boundary values of powers with a real branch point

For a real number `c`, the principal powers `(z - c) ^ α` and `(c - z) ^ α` are holomorphic in the
upper half-plane. This file gives their limits at a real point `x`, which is any point other than
`c`, and may be `c` itself when `α` has positive real part.

* `(z - c) ^ α` tends to its value `(x - c) ^ α`, on both sides of `c`, since the principal argument
  is continuous up to the negative real axis from above (`tendsto_sub_ofReal_cpow`).
* `(c - z) ^ α` tends to `(x - c) ^ α e^{-iπα}` (`tendsto_ofReal_sub_cpow`). For `x > c`
  this differs in general from its value at `x`: the point `c - z` approaches the negative real axis
  from below, across the cut of the principal power. For real `α` and `x ≥ c` the imaginary part of
  the value `(x - c) ^ α e^{-iπα}` is `-sin(πα) (x - c) ^ α` (`im_sub_cpow_mul_exp`), an algebraic
  identity that holds at the branch point `x = c` for every real `α` and gives the imaginary part
  of this limit wherever `tendsto_ofReal_sub_cpow` applies. For `α ≥ 0` and `|c| ≤ |z|` the power
  is bounded by `(2 |z|) ^ α` (`norm_ofReal_sub_cpow_le`).

For the two branch points `±a`, `√(a² - z²)` tends to `-i √(x² - a²)` at a point `x ≥ a`
(`tendsto_sqrt_sq_sub_sq`).
-/

public section

namespace EpsilonEridani

open Complex Filter Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

variable {α : ℂ} {c x : ℝ}

/-- The principal power `(z - c) ^ α` is continuous from the upper half-plane at every real point
except the branch point `c`, and there too if `α` has positive real part. -/
theorem tendsto_sub_ofReal_cpow (h : x ≠ c ∨ 0 < α.re) :
    Tendsto (fun z : ℂ ↦ (z - c) ^ α) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 ((x - c : ℂ) ^ α)) := by
  have hsub : Tendsto (fun z : ℂ ↦ z - c) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (x - c : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun z : ℂ ↦ z - c).continuousAt
  have him : ∀ᶠ z : ℂ in 𝓝[upperHalfPlaneSet] (x : ℂ), 0 < (z - c).im := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz
  rcases h with hx | hα
  · have hne : (x - c : ℂ) ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne hx)
    rw [cpow_def_of_ne_zero hne]
    refine ((hsub.clog_of_im_nonneg (him.mono fun _ ↦ le_of_lt) hne).mul_const α).cexp.congr' ?_
    filter_upwards [hsub.eventually_ne hne] with z hz using (cpow_def_of_ne_zero hz α).symm
  · exact (TauCeti.continuousOn_cpow_const_im_nonneg hα (x - c : ℂ) (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsub, him.mono fun _ ↦ le_of_lt⟩)

/-- As `z` tends to a real point `x` from the upper half-plane, the principal power `(c - z) ^ α`
tends to `(x - c) ^ α` times the phase `e^{-iπα}`. The point `x` may be the branch point `c` if `α`
has positive real part. -/
theorem tendsto_ofReal_sub_cpow (h : x ≠ c ∨ 0 < α.re) :
    Tendsto (fun z : ℂ ↦ (c - z) ^ α) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 ((x - c : ℂ) ^ α * exp (-(Real.pi * I * α)))) := by
  refine ((tendsto_sub_ofReal_cpow h).mul_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hphase : (Real.pi * α * I + -(Real.pi * I * α) : ℂ) = 0 := by ring
  rw [TauCeti.sub_cpow_eq_exp_mul_sub_cpow_of_im_pos hz, mul_right_comm, ← exp_add, hphase,
    exp_zero, one_mul]

/-- For a real exponent `α` and `c ≤ x`, the imaginary part of the value
`(x - c) ^ α e^{-iπα}` is `-sin(πα) (x - c) ^ α`. This is an algebraic identity about the value of
the power at the nonnegative real number `x - c`, and holds at the branch point `x = c` for every
real `α`. By `tendsto_ofReal_sub_cpow` it gives the imaginary part of the limit of `(c - z) ^ α`
from the upper half-plane at every `x` with `x ≠ c` or `0 < α`, the hypotheses of that theorem. -/
theorem im_sub_cpow_mul_exp {α : ℝ} (h : c ≤ x) :
    ((x - c : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α))).im =
      -Real.sin (Real.pi * α) * (x - c) ^ α := by
  have hexp : (-(Real.pi * I * α) : ℂ) = ((-(Real.pi * α) : ℝ) : ℂ) * I := by push_cast; ring
  rw [← ofReal_sub, ← ofReal_cpow (sub_nonneg.mpr h), hexp, im_ofReal_mul, exp_ofReal_mul_I_im,
    Real.sin_neg]
  ring

/-- For a real exponent `α ≥ 0`, and `|z|` at least `|c|`, the power `(c - z) ^ α` is bounded by
`(2 |z|) ^ α`. -/
theorem norm_ofReal_sub_cpow_le {α : ℝ} {z : ℂ} (hα : 0 ≤ α) (hc : |c| ≤ ‖z‖) :
    ‖(c - z : ℂ) ^ (α : ℂ)‖ ≤ (2 * ‖z‖) ^ α := by
  rw [norm_cpow_real]
  rw [← Real.norm_eq_abs, ← norm_real] at hc
  gcongr
  linarith [norm_sub_le (c : ℂ) z]

/-- As `z` tends to a real point `x ≥ a > 0` from the upper half-plane, the principal square root
`√(a² - z²)` tends to `-i √(x² - a²)`. The point `x` may be the branch point `a`. -/
theorem tendsto_sqrt_sq_sub_sq {a : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    Tendsto (fun z : ℂ ↦ Complex.sqrt (a ^ 2 - z ^ 2)) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 (-(√(x ^ 2 - a ^ 2) * I))) := by
  have hr : 0 ≤ x ^ 2 - a ^ 2 := sub_nonneg.mpr (by gcongr)
  -- squaring maps the upper half-plane near `x` to the upper half-plane near `x²`
  have hmap : Tendsto (fun z : ℂ ↦ z ^ 2) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝[upperHalfPlaneSet] ((x ^ 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · rw [ofReal_pow]
      exact (continuous_pow 2).tendsto _
    · filter_upwards [self_mem_nhdsWithin, tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_re.tendsto (x : ℂ)) |>.eventually_const_lt (ha.trans_le hx)] with z hz hz'
      rw [sq, mul_im]
      positivity
  have hexp : exp (-(Real.pi * I * 2⁻¹)) = -I := by
    rw [show -(Real.pi * I * 2⁻¹ : ℂ) = -(Real.pi / 2 * I) by ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  have := (tendsto_ofReal_sub_cpow (x := x ^ 2) (c := a ^ 2) (α := 2⁻¹)
    (Or.inr (by norm_num))).comp hmap
  convert this using 2
  · simp [Complex.sqrt]
  · rw [hexp, ← ofReal_sub, Real.sqrt_eq_rpow, ofReal_cpow hr]
    push_cast
    ring_nf

end EpsilonEridani
