/-
Copyright (c) 2026 Joseph Tooby-Smith, Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Transform

/-!
# Equilibria of autonomous ODEs

* `IsIntegralCurveOn.eqOn_const_of_eq_zero`: an integral curve of an autonomous vector field on a
  preconnected set that passes through a zero of the field, where the field is `C¹`, is constant:
  equilibria are not reached in finite time. It is the uniqueness theorem
  `IsPreconnected.ode_eqOn_of_contDiffAt` of TauCeti applied with the constant solution.

Uniqueness of solutions itself is `IsPreconnected.ode_eqOn` and
`IsPreconnected.ode_eqOn_of_contDiffAt` in `TauCeti.Analysis.ODE.ExistUnique`.
-/

@[expose] public section

open Set

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equilibria are not reached.** An integral curve on a preconnected set of an autonomous
vector field `v` that takes a value at a zero of `v`, where `v` is `C¹`, is constant on the set:
it agrees with the constant solution there by uniqueness. -/
theorem _root_.IsIntegralCurveOn.eqOn_const_of_eq_zero {v : E → E} {f : ℝ → E} {s : Set ℝ}
    {t₁ : ℝ} (hf : IsIntegralCurveOn f (fun _ => v) s) (hs : IsPreconnected s) (ht₁ : t₁ ∈ s)
    (hv : ContDiffAt ℝ 1 v (f t₁)) (h : v (f t₁) = 0) :
    EqOn f (fun _ => f t₁) s :=
  (hs.ode_eqOn_of_contDiffAt (V := fun p : ℝ × E => v p.2) (f := fun _ => f t₁) (g := f)
    (fun t _ => hv.comp (t, f t₁) contDiffAt_snd) ht₁ rfl
    ((isIntegralCurve_const (v := fun _ => v) fun _ => h).isIntegralCurveOn s)
    -- `IsIntegralCurveOn f (fun _ => v) s` unfolds to `∀ t ∈ s, HasDerivWithinAt f (v (f t)) s t`.
    fun t ht => hf t ht).symm

end EpsilonEridani
