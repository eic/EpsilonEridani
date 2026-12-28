/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Rational densities and real parameter slices

The quotient criterion lets rational densities have factors with zero exponent without
imposing analyticity or nonvanishing on those factors. For an imaginary regulator,
the regulated density is jointly analytic in the regulator and the density variable
where the shifted denominators with nonzero exponent are nonzero.

Reality along a parameter slice extends to its limit points when the imaginary part
is continuous within the parameter set.
-/

public section

namespace EpsilonEridani

/-- A quotient by a product of powers is analytic where its numerator and all
denominators with nonzero exponent are analytic and those denominators are nonzero. -/
theorem analyticAt_div_prod_pow {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {p : E}
    {N : E → 𝕜} {D : ι → E → 𝕜}
    (a : ι → ℕ) (hN : AnalyticAt 𝕜 N p)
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

/-- A regulated rational density is jointly analytic in the complex regulator and the density
variable wherever the shifted denominators with nonzero exponent are nonzero and the
corresponding unshifted data are analytic. -/
theorem analyticAt_div_prod_pow_add_mul_I {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : E → ℂ} {D : ι → E → ℂ} {u : E} {ε : ℂ}
    (m : ι → ℕ) (hN : AnalyticAt ℂ N u) (hD : ∀ j, m j ≠ 0 → AnalyticAt ℂ (D j) u)
    (hne : ∀ j, m j ≠ 0 → D j u + ε * Complex.I ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × E ↦ N p.2 /
      ∏ j, (D j p.2 + p.1 * Complex.I) ^ m j) (ε, u) := by
  exact analyticAt_div_prod_pow (p := (ε, u))
    (D := fun j p ↦ D j p.2 + p.1 * Complex.I) m (hN.comp analyticAt_snd)
    (fun j hj ↦ ((hD j hj).comp analyticAt_snd).add (analyticAt_fst.mul analyticAt_const))
    hne

open Filter Topology in
/-- If the imaginary part is continuous within `S` along a parameter slice and eventually
vanishes there near a closure point `z₀`, it vanishes at `z₀`. -/
theorem im_eq_zero_of_eventually_im_eq_zero_on_slice
    {V E : Type*} [TopologicalSpace V] {S : Set V} {z₀ : V} {g : V × E → ℂ} {w : E}
    (hz₀ : z₀ ∈ closure S) (hg : ContinuousWithinAt (fun z ↦ (g (z, w)).im) S z₀)
    (hreal : ∀ᶠ z in 𝓝[S] z₀, (g (z, w)).im = 0) : (g (z₀, w)).im = 0 := by
  have hneBot : NeBot (𝓝[S] z₀) := mem_closure_iff_nhdsWithin_neBot.mp hz₀
  exact tendsto_nhds_unique_of_eventuallyEq hg tendsto_const_nhds hreal

end EpsilonEridani
