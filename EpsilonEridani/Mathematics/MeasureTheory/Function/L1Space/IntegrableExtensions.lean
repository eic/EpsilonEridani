/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import EpsilonEridani.Mathematics.MeasureTheory.Function.LpSeminorm.BasicExtensions

/-!
# Integrability of dominated products and of functions near a constant

If `g * h` is integrable and `f` is bounded by a constant times `g`, then `f * h` is integrable
(`MeasureTheory.Integrable.mul_of_norm_le_mul_norm`). The factor `h` need not be measurable on its
own. This is the form of domination met when a spectrum `f` is compared with a reference spectrum
`g`, both integrated against the same response `h`.

Under a finite measure, a measurable function that stays within a bounded distance of a constant is
integrable (`MeasureTheory.Integrable.of_bound_const_sub`).
-/

public section

namespace MeasureTheory

/-- If `g * h` is integrable and `‖f‖ ≤ C * ‖g‖` almost everywhere, then `f * h` is integrable. No
measurability of `h` is assumed: where `g` vanishes so does `f`, and elsewhere `h` is the ratio of
the measurable functions `g * h` and `g`. -/
theorem Integrable.mul_of_norm_le_mul_norm {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedField 𝕜] {f g h : α → 𝕜} {C : ℝ} (hgh : Integrable (fun x ↦ g x * h x) μ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) : Integrable (fun x ↦ f x * h x) μ := by
  -- `f * h` is the integrable `g * h` times the ratio `f / g`, which is bounded by `|C|`.
  refine (hgh.bdd_mul (c := |C|) (hf.div₀ hg) ?_).congr ?_
  · filter_upwards [hle] with x hx
    rw [Pi.div_apply, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg _)
      (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
  · filter_upwards [hle] with x hx
    rw [Pi.div_apply, ← mul_assoc, div_mul_cancel_of_imp fun h₀ ↦ by simpa [h₀] using hx]

/-- A function whose distance `‖c - f x‖` from a constant `c` is a.e. at most `C` is integrable for
a finite measure. This is the case `p = 1` of `MeasureTheory.MemLp.of_bound_const_sub`. -/
theorem Integrable.of_bound_const_sub {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ)
    (c : E) (C : ℝ) (hfC : ∀ᵐ x ∂μ, ‖c - f x‖ ≤ C) : Integrable f μ :=
  memLp_one_iff_integrable.1 (.of_bound_const_sub hf c C hfC)

end MeasureTheory
