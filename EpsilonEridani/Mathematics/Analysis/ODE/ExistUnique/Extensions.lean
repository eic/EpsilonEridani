/-
Copyright (c) 2026 Joseph Tooby-Smith, Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.ExistUnique

/-!
# Uniqueness of ODE solutions for vector fields Lipschitz on balls, and equilibria

Mathlib's `ODE_solution_unique_of_mem_Icc` needs one Lipschitz constant on a set that contains
both solutions. For a vector field that is only Lipschitz on each closed ball, with a constant
depending on the radius (a quadratic vector field, say), a continuous solution on a compact
interval is bounded, so it stays in one such ball. This file records that step:

* `ODE_solution_unique_of_mem_Icc_of_lipschitzOnWith_closedBall`: two solutions on `Ioo a b`,
  continuous on `Icc a b` and agreeing at a point of `Ioo a b`, agree on `Icc a b`, when the
  vector field is Lipschitz on every closed ball centred at the origin.

The lemma is the uniqueness step inlined in the proof of `bkSolution_unique_on_Icc` in
`EpsilonEridani/QFT/Factorization/Evolution/SmallX.lean` (Joseph Tooby-Smith), generalised from the
Balitsky-Kovchegov right-hand side to an arbitrary time-dependent vector field.

* `IsIntegralCurveOn.eqOn_const_of_eq_zero`: an integral curve of an autonomous vector field on a
  preconnected set that passes through a zero of the field, where the field is `C¹`, is constant:
  equilibria are not reached in finite time. It is the uniqueness theorem
  `IsPreconnected.ode_eqOn_of_contDiffAt` of TauCeti applied with the constant solution.
-/

@[expose] public section

open Metric Set

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness of ODE solutions on a compact interval for a vector field that is Lipschitz on
every closed ball centred at the origin, with a constant that may depend on the radius. No bound
on the solutions is assumed: continuity on the compact interval supplies one. -/
theorem _root_.ODE_solution_unique_of_mem_Icc_of_lipschitzOnWith_closedBall
    {v : ℝ → E → E} {f g : ℝ → E} {a b t₀ : ℝ}
    (hv : ∀ R, 0 ≤ R → ∃ K, ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (closedBall 0 R))
    (ht : t₀ ∈ Ioo a b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t)
    (heq : f t₀ = g t₀) :
    EqOn f g (Icc a b) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨K, hK⟩ := hv (max (max R₁ R₂) 0) (le_max_right _ _)
  refine ODE_solution_unique_of_mem_Icc hK ht hf hf' (fun t ht => ?_) hg hg' (fun t ht => ?_) heq
  · exact mem_closedBall_zero_iff.2 ((hR₁ t (Ioo_subset_Icc_self ht)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · exact mem_closedBall_zero_iff.2 ((hR₂ t (Ioo_subset_Icc_self ht)).trans
      ((le_max_right _ _).trans (le_max_left _ _)))

/-- **Equilibria are not reached.** An integral curve on a preconnected set of an autonomous
vector field `v` that takes a value at a zero of `v`, where `v` is `C¹`, is constant on the set:
it agrees with the constant solution there by uniqueness. -/
theorem _root_.IsIntegralCurveOn.eqOn_const_of_eq_zero {v : E → E} {f : ℝ → E} {s : Set ℝ}
    {t₁ : ℝ} (hf : IsIntegralCurveOn f (fun _ => v) s) (hs : IsPreconnected s) (ht₁ : t₁ ∈ s)
    (hv : ContDiffAt ℝ 1 v (f t₁)) (h : v (f t₁) = 0) :
    EqOn f (fun _ => f t₁) s :=
  (hs.ode_eqOn_of_contDiffAt (V := fun p : ℝ × E => v p.2) (f := fun _ => f t₁) (g := f)
    (fun t _ => hv.comp (t, f t₁) contDiffAt_snd) ht₁ rfl
    (fun t _ => by simpa [h] using hasDerivWithinAt_const t s (f t₁))
    -- `IsIntegralCurveOn f (fun _ => v) s` unfolds to `∀ t ∈ s, HasDerivWithinAt f (v (f t)) s t`.
    fun t ht => hf t ht).symm

end EpsilonEridani
