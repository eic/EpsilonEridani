/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Analyticity of rational densities and their slices

The quotient criterion lets rational densities have factors with zero exponent without
imposing analyticity or nonvanishing on those factors. For an imaginary regulator,
joint analyticity at zero regulator on a displaced contour gives continuity as the
regulator tends to zero. Continuity of the imaginary part on a fixed-coordinate slice
also extends reality of a density to closure points of the real parameter set.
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

/-- At a fixed parameter `z`, a regulated rational density is jointly analytic in the
complex regulator and the other variable wherever the shifted denominators with
nonzero exponent are nonzero and the corresponding unshifted data are analytic. -/
theorem analyticAt_div_prod_pow_add_mul_I {V E ι : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : V × E → ℂ} {D : ι → V × E → ℂ} {m : ι → ℕ} {z : V} {u : E} {ε : ℂ}
    (hN : AnalyticAt ℂ N (z, u)) (hD : ∀ j, m j ≠ 0 → AnalyticAt ℂ (D j) (z, u))
    (hne : ∀ j, m j ≠ 0 → D j (z, u) + ε * Complex.I ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × E ↦ N (z, p.2) /
      ∏ j, (D j (z, p.2) + p.1 * Complex.I) ^ m j) (ε, u) := by
  have hp : AnalyticAt ℂ (fun p : ℂ × E ↦ (z, p.2)) (ε, u) :=
    analyticAt_const.prod analyticAt_snd
  exact analyticAt_div_prod_pow
    (D := fun j p ↦ D j (z, p.2) + p.1 * Complex.I) (hN.comp_of_eq hp rfl)
    (fun j hj ↦ ((hD j hj).comp_of_eq hp rfl).add (analyticAt_fst.mul analyticAt_const))
    hne

/-- At fixed second coordinate, the imaginary part of a jointly analytic function is
continuous in the first coordinate. -/
theorem continuousAt_im_prod_mk_const_of_analyticAt {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : V × E → ℂ} {z : V} {u : E}
    (hF : AnalyticAt ℂ F (z, u)) : ContinuousAt (fun w ↦ (F (w, u)).im) z :=
  Complex.continuous_im.continuousAt.comp
    (hF.continuousAt.comp_of_eq (continuous_id.prodMk continuous_const).continuousAt rfl)

end EpsilonEridani
