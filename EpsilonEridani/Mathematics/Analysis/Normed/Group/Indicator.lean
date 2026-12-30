/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.Algebra.Notation.Indicator

/-!
# Radial indicators

The indicator of a closed ball about the origin applied to a constant is the indicator
of a real half-line evaluated at the norm.
-/

public section

namespace EpsilonEridani

open Metric Set

/-- A constant restricted to a closed ball about the origin in terms of the norm. -/
lemma indicator_closedBall_zero_const {X E : Type*} [SeminormedAddGroup X] [Zero E]
    (R : ℝ) (c : E) (x : X) :
    (closedBall 0 R).indicator (fun _ => c) x = (Iic R).indicator (fun _ => c) ‖x‖ := by
  have h : (norm : X → ℝ) ⁻¹' Iic R = closedBall 0 R := by
    ext y
    exact mem_closedBall_zero_iff.symm
  rw [← h]
  exact (indicator_comp_right (s := Iic R) norm (g := fun _ => c) (x := x)).symm

end EpsilonEridani
