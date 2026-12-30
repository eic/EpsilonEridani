/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Radial indicators

The indicator of a closed ball about the origin applied to a radial profile is the indicator
of a real half-line applied to the profile and evaluated at the norm.
-/

public section

namespace EpsilonEridani

open Metric Set

/-- Restricting a radial profile to a closed ball about the origin amounts to restricting the
profile to radii at most `R`. -/
lemma indicator_closedBall_zero_norm {X E : Type*} [SeminormedAddGroup X] [Zero E]
    (R : ℝ) (f : ℝ → E) (x : X) :
    (closedBall 0 R).indicator (fun y => f ‖y‖) x = (Iic R).indicator f ‖x‖ := by
  have h : (norm : X → ℝ) ⁻¹' Iic R = closedBall 0 R := by
    ext y
    exact mem_closedBall_zero_iff.symm
  rw [← h]
  exact (indicator_comp_right (s := Iic R) norm (g := f) (x := x)).symm

end EpsilonEridani
