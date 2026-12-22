/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Measurability of functions that do not increase with the norm

Extensions to `Mathlib.MeasureTheory.Constructions.BorelSpace.Metric`. A function `f` on a
real normed space, with values in a second-countable linear order such as `ℝ`, that does not
increase with the norm, `‖x‖ ≤ ‖y‖ → f y ≤ f x`, is an antitone function of `‖x‖`, and is
therefore measurable (`measurable_of_norm_le_imp_le`). No measurability needs to be assumed:
radially decreasing profiles, such as the hard-sphere, Gaussian and Woods–Saxon densities, are
measurable for this reason alone.
-/

public section

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [LinearOrder α]
  [OrderTopology α] [SecondCountableTopology α]

/-- A function on a real normed space, with values in a linear order, that does not increase with
the norm, `‖x‖ ≤ ‖y‖ → f y ≤ f x`, is measurable: it is an antitone function of the norm. -/
theorem measurable_of_norm_le_imp_le {f : E → α} (hf : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f y ≤ f x) :
    Measurable f := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.measurable
  -- Evaluate `f` along a ray: `g r = f (max r 0 • e)` with `‖e‖ = 1`, so that the point has norm
  -- `max r 0` and `f x = g ‖x‖`.
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hnorm (r : ℝ) : ‖max r 0 • e‖ = max r 0 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (le_max_right r 0)]
  have hg : Antitone fun r : ℝ => f (max r 0 • e) := fun r s hrs =>
    hf (by rw [hnorm, hnorm]; exact max_le_max_right 0 hrs)
  have hfg : f = (fun r : ℝ => f (max r 0 • e)) ∘ norm := by
    ext x
    have hx : ‖max ‖x‖ 0 • e‖ = ‖x‖ := by rw [hnorm, max_eq_left (norm_nonneg x)]
    exact le_antisymm (hf hx.le) (hf hx.ge)
  rw [hfg]
  exact hg.measurable.comp measurable_norm
