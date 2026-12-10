/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Separation of variables for scalar integral curves

* `IsIntegralCurveOn.comp_eqOn_add_mul`: separation of variables for a scalar equation. If `G`
  is differentiable along a scalar integral curve `f` of `v` on a preconnected set, with
  `G'(f t) · v(t, f t)` equal to a constant `c`, then `G ∘ f` is affine with slope `c`. It is
  TauCeti's `IsPreconnected.eq_of_hasDerivWithinAt_zero` applied to `t ↦ G (f t) - c t`.

Only the definition of an integral curve and a mean-value argument are needed, not uniqueness of
solutions.
-/

@[expose] public section

open Set

namespace EpsilonEridani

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
