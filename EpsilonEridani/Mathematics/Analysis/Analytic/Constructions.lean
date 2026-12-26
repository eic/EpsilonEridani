/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Analytic.Constructions

/-!
# Analyticity of quotients by products of powers
-/

public section

namespace EpsilonEridani

/-- A quotient by a product of powers is analytic where its numerator and all
denominators with nonzero exponent are analytic and those denominators are nonzero. -/
theorem analyticAt_div_prod_pow {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {p : E}
    {N : E → 𝕜} {D : ι → E → 𝕜} {a : ι → ℕ}
    (hN : AnalyticAt 𝕜 N p)
    (hD : ∀ j, a j ≠ 0 → AnalyticAt 𝕜 (D j) p)
    (hne : ∀ j, a j ≠ 0 → D j p ≠ 0) :
    AnalyticAt 𝕜 (fun q ↦ N q / ∏ j, D j q ^ a j) p := by
  refine hN.div (Finset.analyticAt_fun_prod _ fun j _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  · by_cases hj : a j = 0
    · simpa only [hj, pow_zero] using analyticAt_const (v := (1 : 𝕜)) (x := p) (𝕜 := 𝕜)
    · exact (hD j hj).pow (a j)
  · by_cases hj : a j = 0
    · simp [hj]
    · exact pow_ne_zero _ (hne j hj)

end EpsilonEridani
