/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Radial indicators

Restricting a radial function to points whose norm lies in a set amounts to restricting the
profile to that set. A closed ball about the origin corresponds to a real half-line.
-/

public section

namespace EpsilonEridani

open Metric Set

/-- Restricting a radial function to the points whose norm lies in `s` is restricting its profile
to `s`. -/
theorem indicator_preimage_norm {X E : Type*} [Norm X] [Zero E] (s : Set ℝ) (f : ℝ → E) :
    ((norm : X → ℝ) ⁻¹' s).indicator (fun x ↦ f ‖x‖) = fun x ↦ s.indicator f ‖x‖ :=
  funext fun _ ↦ indicator_comp_right (s := s) (g := f) norm

/-- Restricting a radial profile to a closed ball about the origin amounts to restricting the
profile to radii at most `R`. -/
lemma indicator_closedBall_zero_norm {X E : Type*} [SeminormedAddGroup X] [Zero E]
    (R : ℝ) (f : ℝ → E) (x : X) :
    (closedBall 0 R).indicator (fun y => f ‖y‖) x = (Iic R).indicator f ‖x‖ := by
  have h : (norm : X → ℝ) ⁻¹' Iic R = closedBall 0 R := by
    ext y
    exact mem_closedBall_zero_iff.symm
  rw [← h]
  exact congrFun (indicator_preimage_norm (Iic R) f) x

end EpsilonEridani
