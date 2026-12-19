/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Non-integrability of `f(x) / x` at `0⁺` and of `c / (1 - x)` at `1⁻`

Mathlib proves that `x ↦ x⁻¹` is not interval integrable across `0` (`intervalIntegrable_inv_iff`)
and that `x ↦ (x - c)⁻¹` is not interval integrable across `c` (`intervalIntegrable_sub_inv_iff`).
By comparison, the same holds for `x ↦ f(x) / x` on any right neighbourhood of `0` as soon as
`|f|` stays above a positive constant as `x → 0⁺`: a function divided by `x` is integrable at `0`
only if it does not stay away from zero there. This is the obstruction to finiteness of an
inverse moment `∫₀¹ f(x) / x dx` for a function that does not vanish at the endpoint. Dually,
a constant multiple of `1 / (1 - x)` cannot agree almost everywhere on a left neighbourhood of
`1` with an integrable function unless the constant vanishes: this is what makes the coefficient
of the plus prescription `[1 / (1 - z)]₊` in a splitting kernel's normal form unique.

* `EpsilonEridani.not_integrableOn_div_of_eventually_le_abs`: if `c ≤ |f x|` for some `c > 0`
  and all small positive `x`, then `x ↦ f x / x` is not integrable on any `s ∈ 𝓝[>] 0`.
* `EpsilonEridani.not_integrableOn_div_of_continuousWithinAt`: in particular, if `f` is continuous
  at `0` within such an `s` and `f 0 ≠ 0`, then `x ↦ f x / x` is not integrable on `s`.
* `EpsilonEridani.eq_zero_of_ae_eq_const_mul_inv_one_sub_of_integrableOn`: if `c / (1 - x)` agrees
  almost everywhere on `(a, 1)` with a function integrable there, then `c = 0`.
-/

public section

open MeasureTheory Set Filter Topology

namespace EpsilonEridani

/-- **A function bounded away from zero at `0⁺`, divided by `x`, is not integrable there**: if
`c ≤ |f x|` for some `c > 0` and all small positive `x`, then `x ↦ f x / x` is not integrable on
any right neighbourhood `s` of `0`, by comparison with `x⁻¹`. -/
theorem not_integrableOn_div_of_eventually_le_abs {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ x in 𝓝[>] 0, c ≤ |f x|) (hs : s ∈ 𝓝[>] (0 : ℝ)) :
    ¬ IntegrableOn (fun x => f x / x) s := by
  intro hint
  obtain ⟨δ, hδ, hδ'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hf.and hs)
  -- on `(0, δ)` the function `x⁻¹` is dominated by `|f x / x| / c`
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 δ) := by
    refine Integrable.mono' ((hint.mono_set fun x hx => (hδ' hx).2).norm.const_mul c⁻¹)
      measurable_inv.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx => ?_))
    have hx₀ : 0 < x := hx.1
    rw [norm_inv, norm_div, Real.norm_of_nonneg hx₀.le, Real.norm_eq_abs]
    calc x⁻¹ = c⁻¹ * (c / x) := by field_simp
      _ ≤ c⁻¹ * (|f x| / x) := by gcongr; exact (hδ' hx).1
  have hII := (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).2 hinv
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h0 | h0
  · exact hδ.ne h0
  · exact h0 left_mem_uIcc

/-- **A function continuous and non-zero at `0`, divided by `x`, is not integrable at `0⁺`**: if
`f` is continuous at `0` within a right neighbourhood `s` of `0` and `f 0 ≠ 0`, then
`x ↦ f x / x` is not integrable on `s`, since `|f|` stays above `|f 0| / 2` near `0`. -/
theorem not_integrableOn_div_of_continuousWithinAt {f : ℝ → ℝ} {s : Set ℝ}
    (hc : ContinuousWithinAt f s 0) (h0 : f 0 ≠ 0) (hs : s ∈ 𝓝[>] (0 : ℝ)) :
    ¬ IntegrableOn (fun x => f x / x) s := by
  have hlim : ∀ᶠ x in 𝓝[s] 0, |f 0| / 2 < |f x| :=
    (continuous_abs.continuousAt.comp_continuousWithinAt hc).eventually_const_lt
      (half_lt_self (abs_pos.2 h0))
  exact not_integrableOn_div_of_eventually_le_abs (half_pos (abs_pos.2 h0))
    ((hlim.filter_mono (nhdsWithin_le_of_mem hs)).mono fun x hx => hx.le) hs

/-- **A constant multiple of `1 / (1 - x)` is almost nowhere an integrable function near `1⁻`**:
if `c / (1 - x)` agrees almost everywhere on `(a, 1)` with a function integrable there, then
`c = 0`, since otherwise `1 / (1 - x)` itself would be integrable on `(a, 1)` and `(x - 1)⁻¹`
interval integrable across `x = 1`, contradicting `intervalIntegrable_sub_inv_iff`. The
non-integrable singularity at `1` cannot hide in an almost-everywhere class of integrable
functions. -/
theorem eq_zero_of_ae_eq_const_mul_inv_one_sub_of_integrableOn {c : ℝ} {f : ℝ → ℝ} {a : ℝ}
    (ha : a < 1) (hf : IntegrableOn f (Ioo a 1))
    (h : (fun x => c * (1 - x)⁻¹) =ᵐ[volume.restrict (Ioo a 1)] f) : c = 0 := by
  by_contra hc
  -- `1 / (1 - x)` is integrable on `(a, 1)`: it agrees there a.e. with the integrable `f / c`.
  have hinv : IntegrableOn (fun x => (1 - x)⁻¹) (Ioo a 1) := by
    refine (hf.div_const c).congr ?_
    filter_upwards [h] with x hx
    rw [← hx, mul_div_cancel_left₀ _ hc]
  -- So `(x - 1)⁻¹` is interval integrable across `x = 1`: it is the negative of `1 / (1 - x)`.
  have hII : IntervalIntegrable (fun x => (x - 1)⁻¹) volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).2
      (hinv.neg.congr (by filter_upwards with x; rw [Pi.neg_apply, neg_inv, neg_sub]))
  rcases intervalIntegrable_sub_inv_iff.1 hII with h0 | h1
  · exact ha.ne h0
  · exact h1 (by rw [uIcc_of_le ha.le]; exact right_mem_Icc.2 ha.le)

end EpsilonEridani
