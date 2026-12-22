/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Derivatives of parametric integrals within a set

Mathlib's `hasFDerivAt_integral_of_dominated_loc_of_lip'` differentiates `x ↦ ∫ F x a ∂μ` under
the integral sign at an interior point, from a pointwise Lipschitz bound at `x₀` on a
neighbourhood of `x₀` (the primed form; the unprimed names take `LipschitzOnWith`). This
file gives the one-sided analogue, for a derivative within a set `s`: the Lipschitz bound
`‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖` is needed only for `x` near `x₀` in `s`, and the
pointwise derivatives are derivatives within `s`. It applies, for instance, to a one-sided slope
at the endpoint of a half-line, where no two-sided Lipschitz bound is available.

* `hasDerivWithinAt_integral_of_dominated_loc_of_lip'`: under these hypotheses
  `x ↦ ∫ F x a ∂μ` has derivative `∫ F' a ∂μ` at `x₀` within `s`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] {F : 𝕜 → α → E} {F' : α → E} {x₀ : 𝕜} {s : Set 𝕜}
  {bound : α → ℝ}

namespace EpsilonEridani

/-- **Differentiation under the integral sign within a set.** If `F x` is a.e.-strongly
measurable for `x` near `x₀` in `s`, `F x₀` is integrable, `‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖`
for `x` near `x₀` in `s` with an integrable `bound`, and `x ↦ F x a` has derivative `F' a` at
`x₀` within `s` for almost every `a`, then `x ↦ ∫ F x a ∂μ` has derivative `∫ F' a ∂μ` at `x₀`
within `s`. -/
theorem hasDerivWithinAt_integral_of_dominated_loc_of_lip'
    (hF_meas : ∀ᶠ x in 𝓝[s] x₀, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (h_lip : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ a ∂μ, ‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, HasDerivWithinAt (F · a) (F' a) s x₀) :
    HasDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) s x₀ := by
  have hs : 𝓝[s \ {x₀}] x₀ ≤ 𝓝[s] x₀ := nhdsWithin_mono _ sdiff_subset
  -- Near `x₀` in `s`, `F x` is integrable: it differs from `F x₀` by at most `bound * ‖x - x₀‖`.
  have hF_int' : ∀ᶠ x in 𝓝[s] x₀, Integrable (F x) μ := by
    filter_upwards [hF_meas, h_lip] with x hx hlip
    have hd : Integrable (fun a => F x a - F x₀ a) μ :=
      (bound_integrable.mul_const ‖x - x₀‖).mono' (hx.sub hF_int.1) hlip
    exact (hd.add hF_int).congr (ae_of_all _ fun a => sub_add_cancel (F x a) (F x₀ a))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  -- The slope of the integral is the integral of the slopes, to which dominated convergence
  -- applies with the bound `bound`.
  have hlim : Tendsto (fun x => ∫ a, slope (F · a) x₀ x ∂μ) (𝓝[s \ {x₀}] x₀)
      (𝓝 (∫ a, F' a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ bound_integrable ?_
    · filter_upwards [hs hF_meas] with x hx
      simp only [slope_def_module]
      exact (hx.sub hF_int.1).const_smul (x - x₀)⁻¹
    · filter_upwards [hs h_lip, self_mem_nhdsWithin] with x hlip hx
      have hx' : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx.2)
      filter_upwards [hlip] with a ha
      calc ‖slope (F · a) x₀ x‖ = ‖x - x₀‖⁻¹ * ‖F x a - F x₀ a‖ := by
            simp only [slope_def_module, norm_smul, norm_inv]
        _ ≤ ‖x - x₀‖⁻¹ * (bound a * ‖x - x₀‖) := by gcongr
        _ = bound a := by field_simp
    · filter_upwards [h_diff] with a ha
      exact (hasDerivWithinAt_iff_tendsto_slope.1 ha)
  refine hlim.congr' ?_
  filter_upwards [hs hF_int'] with x hx
  simp only [slope_def_module]
  rw [integral_smul, integral_sub hx hF_int]

end EpsilonEridani
