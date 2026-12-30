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
the identity.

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
integrated coupling is negative it is the identity. -/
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
non-negative above `τ₀`, and let `y = A x` for the generator `A` of `S`. Then the evolution
`U τ x` of `x` from `τ₀` satisfies `∂_τ (U τ x) = (a τ / (2π)) U τ y` for `τ₀ ≤ τ`, where
`U τ y = A (U τ x)` by `couplingEvolution_mem_graph_generator`. -/
theorem hasDerivWithinAt_couplingEvolution (ha : ContinuousOn a (Ici τ₀))
    (h0 : ∀ τ ∈ Ici τ₀, 0 ≤ a τ) (hxy : (x, y) ∈ S.generator.graph) (hτ : τ₀ ≤ τ) :
    HasDerivWithinAt (fun τ => couplingEvolution S a τ₀ τ x)
      ((a τ / (2 * Real.pi)) • couplingEvolution S a τ₀ τ y) (Ici τ₀) τ :=
  S.hasDerivWithinAt_realOperator_comp hxy (hasDerivWithinAt_integratedCouplingLogScale ha hτ)
    (fun _ hs => integratedCouplingLogScale_nonneg hs fun r hr => h0 r hr.1) hτ

/-- **Intertwined evolutions.** A bounded map `L` that carries the graph of the generator of `S`
into the graph of the generator of `T` intertwines the evolution operators of the two semigroups. -/
theorem map_couplingEvolution {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (T : StronglyContinuousSemigroup Y) (L : X →L[ℝ] Y)
    (h : ∀ x y, (x, y) ∈ S.generator.graph → (L x, L y) ∈ T.generator.graph)
    (a : ℝ → ℝ) (τ₀ τ : ℝ) (x : X) :
    L (couplingEvolution S a τ₀ τ x) = couplingEvolution T a τ₀ τ (L x) := by
  simp only [couplingEvolution_def, StronglyContinuousSemigroup.realOperator_def]
  exact S.map_apply_of_forall_mem_graph_generator T L h _ x

/-- For a coupling continuous above `τ₀`, the evolution of every initial value from `τ₀` is
continuous in the final scale. -/
theorem continuousOn_couplingEvolution (ha : ContinuousOn a (Ici τ₀)) (x : X) :
    ContinuousOn (fun τ => couplingEvolution S a τ₀ τ x) (Ici τ₀) :=
  S.continuousOn_realOperator_apply
    (fun _ hτ => (hasDerivWithinAt_integratedCouplingLogScale ha hτ).continuousWithinAt)
    continuousOn_const

/-- **Uniqueness of the evolution.** Let the coupling be continuous and non-negative above `τ₀`. If
`u` solves `∂_τ u = (a τ / (2π)) A u` at the scales above `τ₀`, where `v τ = A (u τ)` for the
generator `A` of `S`, then `u` is the evolution of its value at `τ₀`. -/
theorem eq_couplingEvolution_of_hasDerivWithinAt (ha : ContinuousOn a (Ici τ₀))
    (h0 : ∀ τ ∈ Ici τ₀, 0 ≤ a τ) {u v : ℝ → X}
    (hgraph : ∀ τ ∈ Ici τ₀, (u τ, v τ) ∈ S.generator.graph)
    (hu : ∀ τ ∈ Ici τ₀, HasDerivWithinAt u ((a τ / (2 * Real.pi)) • v τ) (Ici τ₀) τ)
    (hτ : τ₀ ≤ τ) : u τ = couplingEvolution S a τ₀ τ (u τ₀) := by
  have hθ (s : ℝ) (hs : s ∈ Ici τ₀) := hasDerivWithinAt_integratedCouplingLogScale ha hs
  have h := S.eq_realOperator_sub_of_hasDerivWithinAt_smul (b := fun s => a s / (2 * Real.pi)) hτ
    (fun s hs => ((hθ s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    ((monotoneOn_integratedCouplingLogScale ha h0).mono Icc_subset_Ici_self)
    (fun s hs => (hθ s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => ((hu s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => hgraph s hs.1) fun s hs => (hu s hs.1).mono (Ici_subset_Ici.2 hs.1)
  rwa [integratedCouplingLogScale_self, sub_zero] at h

end EpsilonEridani.QFT.Factorization.Evolution
