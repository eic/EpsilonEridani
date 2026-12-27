/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of bundled `Lp` functions

On a finite measure space, integration is additive on `Lp` for `p ≥ 1`.
Scalar multiplication commutes with integration for any exponent.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a finite measure space, integration commutes with addition in `Lp` for `p ≥ 1`. -/
theorem integral_add_lp [IsFiniteMeasure μ] [Fact (1 ≤ p)] (f g : Lp E p μ) :
    ∫ x, (f + g) x ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_add f g)]
  exact integral_add ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)

/-- On a finite measure space, integration commutes with subtraction in `Lp` for `p ≥ 1`. -/
theorem integral_sub_lp [IsFiniteMeasure μ] [Fact (1 ≤ p)] (f g : Lp E p μ) :
    ∫ x, (f - g) x ∂μ = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_sub f g)]
  exact integral_sub ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)

/-- Integration commutes with scalar multiplication in `Lp`. -/
theorem integral_smul_lp {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (a : 𝕜) (f : Lp E p μ) :
    ∫ x, (a • f) x ∂μ = a • ∫ x, f x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_smul a f)]
  exact integral_smul a (⇑f)

end EpsilonEridani
