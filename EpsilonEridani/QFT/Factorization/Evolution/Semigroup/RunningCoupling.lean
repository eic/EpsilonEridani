/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
import EpsilonEridani.Mathematics.Analysis.Semigroups.CauchyProblem.TimeChange
import EpsilonEridani.Mathematics.Analysis.Semigroups.CauchyProblem.UniquenessExtensions
import EpsilonEridani.Mathematics.Analysis.Semigroups.Generator.OrbitDerivativeExtensions
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Evolution between two scales with a running coupling

At leading order the generator of a DGLAP evolution is a fixed operator `A` times
`α_s / (2π)`, so in the log scale `τ = log Q²` the evolution equation is

  `∂_τ f = (a τ / (2π)) A f`,

with `a τ = α_s(e^τ)`. If `A` generates a strongly continuous semigroup `S` on a space of densities,
the evolution from the scale `τ₀` to the scale `τ` is `S` at the integrated coupling
`∫_{τ₀}^{τ} a / (2π)`. This file defines that operator, for any semigroup on a Banach space, and
proves that it solves the equation, that it gives the only solution, and that evolving from one
scale to a second and then to a third is evolving directly.

The coupling is only assumed continuous and non-negative on the scales involved, so a coupling with
a Landau pole below the initial scale is allowed. The evolution runs towards larger scales: a
semigroup need not have an inverse, and where the integrated coupling is negative the operator is
the identity. A divergent integral is the same fallback: the integrated coupling is an interval
integral, which is zero at a coupling that is not interval-integrable between the scales, so the
operator is the identity there too. The theorems that identify the operator with the solution of
the evolution equation therefore assume a coupling that is continuous between the scales, and the
ones that read off its moments after integrating the coupling one that is interval-integrable.

## Main definitions

* `couplingEvolution S a τ₀ τ`: the evolution operator from the log scale `τ₀` to `τ`.

## Main results

* `couplingEvolution_comp_adjacent`: evolution from `τ₀` to `τ₁` followed by evolution from `τ₁` to
  `τ₂` is evolution from `τ₀` to `τ₂`.
* `map_couplingEvolution`: a bounded map that intertwines two generators intertwines the evolutions.
* `couplingEvolution_mem_graph_generator`, `hasDerivWithinAt_couplingEvolution`: the evolution of a
  density in the domain of the generator stays there and solves the equation.
* `eq_couplingEvolution_of_hasDerivWithinAt`: every solution is the evolution of its initial value.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups

namespace EpsilonEridani.QFT.Factorization.Evolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X)
  {a : ℝ → ℝ} {τ₀ τ₁ τ₂ τ : ℝ} {x y : X}

/-- The evolution operator from the log scale `τ₀` to the log scale `τ` for the equation
`∂_τ f = (a τ / (2π)) A f`, where `A` is the generator of `S` and `a` the running coupling as a
function of the log scale: the semigroup at the integrated coupling `∫_{τ₀}^{τ} a / (2π)`. Where the
integrated coupling is negative it is the identity, and it is the identity at a divergent integral
as well: the integrated coupling is an interval integral, which is zero at a coupling that is not
interval-integrable between the scales, as a running coupling with a Landau pole between them is
not. -/
def couplingEvolution (a : ℝ → ℝ) (τ₀ τ : ℝ) : X →L[ℝ] X :=
  S.realOperator (integratedCouplingLogScale a τ₀ τ)

/-- The evolution operator is the semigroup at the integrated coupling. -/
theorem couplingEvolution_def (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    couplingEvolution S a τ₀ τ = S.realOperator (integratedCouplingLogScale a τ₀ τ) :=
  (rfl)

/-- Evolution over an empty scale interval is the identity. -/
@[simp]
theorem couplingEvolution_self (a : ℝ → ℝ) (τ : ℝ) : couplingEvolution S a τ τ = 1 := by
  rw [couplingEvolution_def, integratedCouplingLogScale_self, S.realOperator_zero,
    ContinuousLinearMap.one_def]

/-- **The semigroup property between scales.** For a coupling non-negative and integrable between
the scales, evolving from `τ₀` to `τ₁` and then from `τ₁` to `τ₂` is evolving from `τ₀` to `τ₂`. -/
theorem couplingEvolution_comp_adjacent (h₀₁ : τ₀ ≤ τ₁) (h₁₂ : τ₁ ≤ τ₂)
    (ha : IntervalIntegrable a volume τ₀ τ₂) (h0 : ∀ τ ∈ Icc τ₀ τ₂, 0 ≤ a τ) :
    (couplingEvolution S a τ₁ τ₂).comp (couplingEvolution S a τ₀ τ₁) =
      couplingEvolution S a τ₀ τ₂ := by
  have h₁ : τ₁ ∈ uIcc τ₀ τ₂ := mem_uIcc_of_le h₀₁ h₁₂
  simp only [couplingEvolution_def]
  rw [← S.realOperator_add _ _
      (integratedCouplingLogScale_nonneg h₁₂ fun τ hτ => h0 τ ⟨h₀₁.trans hτ.1, hτ.2⟩)
      (integratedCouplingLogScale_nonneg h₀₁ fun τ hτ => h0 τ ⟨hτ.1, hτ.2.trans h₁₂⟩),
    add_comm, integratedCouplingLogScale_add_adjacent
      (ha.mono_set (uIcc_subset_uIcc_left h₁)) (ha.mono_set (uIcc_subset_uIcc_right h₁))]

/-- The evolution operators preserve the graph of the generator. -/
theorem couplingEvolution_mem_graph_generator (hxy : (x, y) ∈ S.generator.graph)
    (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    (couplingEvolution S a τ₀ τ x, couplingEvolution S a τ₀ τ y) ∈ S.generator.graph :=
  S.realOperator_mem_graph_generator hxy _

variable [CompleteSpace X]

/-- **The evolution operator solves the evolution equation.** Let the coupling be continuous and
non-negative on the range `[τ₀, τ₁]` of scales, and let `y = A x` for the generator `A` of `S`. Then
the evolution `U τ x` of `x` from `τ₀` satisfies `∂_τ (U τ x) = (a τ / (2π)) U τ y` within that
range, where `U τ y = A (U τ x)` by `couplingEvolution_mem_graph_generator`. -/
theorem hasDerivWithinAt_couplingEvolution (ha : ContinuousOn a (Icc τ₀ τ₁))
    (h0 : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ a τ) (hxy : (x, y) ∈ S.generator.graph) (hτ : τ ∈ Icc τ₀ τ₁) :
    HasDerivWithinAt (fun τ => couplingEvolution S a τ₀ τ x)
      ((a τ / (2 * Real.pi)) • couplingEvolution S a τ₀ τ y) (Icc τ₀ τ₁) τ :=
  S.hasDerivWithinAt_realOperator_comp hxy (hasDerivWithinAt_integratedCouplingLogScale ha hτ)
    (fun _ hs => integratedCouplingLogScale_nonneg hs.1 fun r hr => h0 r ⟨hr.1, hr.2.trans hs.2⟩) hτ

/-- **Intertwined evolutions.** A bounded map `L` that carries the graph of the generator of `S`
into the graph of the generator of `T` intertwines the evolution operators of the two semigroups. -/
theorem map_couplingEvolution {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (T : StronglyContinuousSemigroup Y) (L : X →L[ℝ] Y)
    (h : ∀ x y, (x, y) ∈ S.generator.graph → (L x, L y) ∈ T.generator.graph)
    (a : ℝ → ℝ) (τ₀ τ : ℝ) (x : X) :
    L (couplingEvolution S a τ₀ τ x) = couplingEvolution T a τ₀ τ (L x) := by
  simp only [couplingEvolution_def, StronglyContinuousSemigroup.realOperator_def]
  exact S.map_apply_of_forall_mem_graph_generator T L h _ x

/-- For a coupling integrable between the scales `τ₀` and `τ₁`, the evolution of every initial value
from `τ₀` is continuous in the final scale on `[τ₀, τ₁]`. -/
theorem continuousOn_couplingEvolution (ha : IntervalIntegrable a volume τ₀ τ₁) (x : X) :
    ContinuousOn (fun τ => couplingEvolution S a τ₀ τ x) (Icc τ₀ τ₁) :=
  S.continuousOn_realOperator_apply
    ((continuousOn_integratedCouplingLogScale ha).mono Icc_subset_uIcc) continuousOn_const

/-- **Uniqueness of the evolution.** Let the coupling be continuous and non-negative on the range
`[τ₀, τ]` of scales. If `u` is continuous on `[τ₀, τ]` and solves `∂_s u = (a s / (2π)) A u` at
every `s ∈ [τ₀, τ)`, as a derivative from the right and with `v s = A (u s)` for the generator `A`
of `S`, then `u τ` is the evolution of the value of `u` at `τ₀`. -/
theorem eq_couplingEvolution_of_hasDerivWithinAt (hτ : τ₀ ≤ τ) (ha : ContinuousOn a (Icc τ₀ τ))
    (h0 : ∀ s ∈ Icc τ₀ τ, 0 ≤ a s) {u v : ℝ → X} (huc : ContinuousOn u (Icc τ₀ τ))
    (hgraph : ∀ s ∈ Ico τ₀ τ, (u s, v s) ∈ S.generator.graph)
    (hu : ∀ s ∈ Ico τ₀ τ, HasDerivWithinAt u ((a s / (2 * Real.pi)) • v s) (Ici s) s) :
    u τ = couplingEvolution S a τ₀ τ (u τ₀) := by
  have hθ (s : ℝ) (hs : s ∈ Icc τ₀ τ) := hasDerivWithinAt_integratedCouplingLogScale ha hs
  have h := S.eq_realOperator_sub_of_hasDerivWithinAt_smul (b := fun s => a s / (2 * Real.pi)) hτ
    (fun s hs => (hθ s hs).continuousWithinAt)
    (monotoneOn_integratedCouplingLogScale (ha.intervalIntegrable_of_Icc hτ) h0)
    (fun s hs => ((hθ s (Ico_subset_Icc_self hs)).mono
      (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)) huc hgraph hu
  rwa [integratedCouplingLogScale_self, sub_zero] at h

end EpsilonEridani.QFT.Factorization.Evolution
