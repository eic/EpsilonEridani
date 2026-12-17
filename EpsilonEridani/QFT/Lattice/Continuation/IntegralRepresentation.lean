/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.CauchyIntegralExtensions
public import EpsilonEridani.QFT.Lattice.Continuation.Basic

/-!
# Boundary integral representation on the analyticity domain

On a closed ball inside the analyticity domain, the values on the sphere recover a holomorphic
matrix element at every interior separation. For an evaluation point away from the centre, take
the complex line through the centre and that point. At the centre, any complex line through it
suffices. The resulting circle integral uses Cauchy's formula on that complex line.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Continuation

open AffineMap Complex Metric Set

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Boundary integral representation.** Given a closed ball contained in the analyticity
domain `U`, the value at each interior separation `x` can be recovered by integrating the boundary
data `g` along a circle on the sphere. The endpoint `b` lies on the sphere and the complex
coordinate `w` represents `x` in the unit disc parametrised by `lineMap c b`. -/
theorem exists_two_pi_i_inv_smul_circleIntegral_sub_inv_smul_eq
    {f : ComplexSeparation d → F} {U : Set (ComplexSeparation d)}
    {c x : ComplexSeparation d} {r : ℝ} (hf : AnalyticOnNhd ℂ f U)
    (hball : closedBall c r ⊆ U) (hx : x ∈ ball c r) :
    ∃ b ∈ sphere c r, ∃ w ∈ ball (0 : ℂ) 1, lineMap c b w = x ∧
      ∀ g, EqOn f g (sphere c r) →
        ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), (z - w)⁻¹ • g (lineMap c b z)) = f x :=
  DiffContOnCl.exists_two_pi_i_inv_smul_circleIntegral_sub_inv_smul_eq
    (hf.differentiableOn.diffContOnCl_ball hball) hx

end EpsilonEridani.QFT.Lattice.Continuation
