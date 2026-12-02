/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential suppression along a filter

Mathlib's `Real.tendsto_exp_neg_atTop_nhds_zero` says that `e^{-x}` vanishes as `x → ∞`. This file
states the form in which that limit is used for exponentially suppressed remainders: for a rate
`Δ > 0` and a quantity `f` tending to infinity along a filter, the suppression factor
`e^{-Δ (f a - r)}` relative to any reference point `r` vanishes along that filter
(`Real.tendsto_exp_neg_mul_sub_nhds_zero`). It turns a bound `C e^{-Δ (f a - r)}` on a remainder
into the convergence of the remainder to `0`, as for the excited-state contamination of Euclidean
correlators (`EpsilonEridani.QFT.Lattice.Correlator.Basic`).
-/

public section

open Filter Topology

namespace Real

/-- For a rate `Δ > 0` and a quantity `f` tending to infinity along a filter `l`, the exponential
suppression `e^{-Δ (f a - r)}` relative to a reference point `r` tends to `0` along `l`. -/
theorem tendsto_exp_neg_mul_sub_nhds_zero {Δ : ℝ} (hΔ : 0 < Δ) {α : Type*} {l : Filter α}
    {f : α → ℝ} (hf : Tendsto f l atTop) (r : ℝ) :
    Tendsto (fun a => exp (-(Δ * (f a - r)))) l (𝓝 0) := by
  have hsub : Tendsto (fun a => f a - r) l atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-r) hf
  exact tendsto_exp_neg_atTop_nhds_zero.comp (hsub.const_mul_atTop hΔ)

end Real
