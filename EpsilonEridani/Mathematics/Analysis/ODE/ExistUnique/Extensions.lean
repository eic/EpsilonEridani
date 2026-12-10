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
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Equilibria and separation of variables for ODEs

* `IsIntegralCurveOn.eqOn_const_of_eq_zero`: an integral curve of an autonomous vector field on a
  preconnected set that passes through a zero of the field, where the field is `C¹`, is constant:
  equilibria are not reached in finite time. It is the uniqueness theorem
  `IsPreconnected.ode_eqOn_of_contDiffAt` of TauCeti applied with the constant solution.
* `IsIntegralCurveOn.comp_eqOn_add_mul`: separation of variables for a scalar equation. If `G`
  is differentiable along a scalar integral curve `f` of `v` on a preconnected set, with
  `G'(f t) · v(t, f t)` equal to a constant `c`, then `G ∘ f` is affine with slope `c`. It is
  TauCeti's `IsPreconnected.eq_of_hasDerivWithinAt_zero` applied to `t ↦ G (f t) - c t`.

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

/-- **Separation of variables.** Along a scalar integral curve `f` of `v` on a preconnected set,
a function `G` with derivative `G'` at each value of `f` such that `G'(f t) · v(t, f t) = c` grows
affinely with slope `c`: `G (f t) = G (f t₀) + c (t - t₀)`. For an autonomous `v`, `G` is an
antiderivative of `c / v`. -/
theorem _root_.IsIntegralCurveOn.comp_eqOn_add_mul {v : ℝ → ℝ → ℝ} {f G G' : ℝ → ℝ} {s : Set ℝ}
    {t₀ c : ℝ} (hf : IsIntegralCurveOn f v s) (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hG : ∀ t ∈ s, HasDerivAt G (G' (f t)) (f t)) (hc : ∀ t ∈ s, G' (f t) * v t (f t) = c) :
    EqOn (fun t => G (f t)) (fun t => G (f t₀) + c * (t - t₀)) s := by
  -- `t ↦ G (f t) - c t` has derivative zero within `s`.
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun t => G (f t) - c * t) 0 s t := fun t ht =>
    -- `IsIntegralCurveOn f v s` unfolds to `∀ t ∈ s, HasDerivWithinAt f (v t (f t)) s t`.
    (((hG t ht).comp_hasDerivWithinAt t (hf t ht)).sub
      ((hasDerivWithinAt_id t s).const_mul c)).congr_deriv (by simp [hc t ht])
  intro t ht
  have h := hs.eq_of_hasDerivWithinAt_zero hd ht₀ ht
  dsimp only at h ⊢
  linarith

end EpsilonEridani
