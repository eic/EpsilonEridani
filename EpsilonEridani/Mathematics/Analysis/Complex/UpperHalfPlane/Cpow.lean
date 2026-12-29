/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
  from below, across the cut of the principal power.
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

end EpsilonEridani
