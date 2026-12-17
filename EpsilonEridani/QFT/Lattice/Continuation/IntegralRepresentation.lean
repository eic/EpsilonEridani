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
suffices. The resulting circle integral uses `cauchyIntegral_lineMap`.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Continuation

open AffineMap Complex Metric Set

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Boundary integral representation.** Given a closed ball contained in the analyticity
domain `U`, the value at each interior separation `x` can be recovered by integrating the boundary
data `g` along a circle on the sphere. The endpoint `b` lies on the sphere and the complex
coordinate `w` represents `x` in the unit disc parametrised by `lineMap c b`. -/
theorem exists_cauchyIntegral_eq {f : ComplexSeparation d → F} {U : Set (ComplexSeparation d)}
    {c x : ComplexSeparation d} {r : ℝ} (hf : AnalyticOnNhd ℂ f U)
    (hball : closedBall c r ⊆ U) (hx : x ∈ ball c r) :
    ∃ b ∈ sphere c r, ∃ w ∈ ball (0 : ℂ) 1, lineMap c b w = x ∧
      ∀ g, EqOn f g (sphere c r) →
        ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), (z - w)⁻¹ • g (lineMap c b z)) = f x := by
  have hr : 0 < r := nonempty_ball.mp ⟨x, hx⟩
  have hdisc : DiffContOnCl ℂ f (ball c r) := hf.differentiableOn.diffContOnCl_ball hball
  suffices ∃ b ∈ sphere c r, ∃ w ∈ ball (0 : ℂ) 1, lineMap c b w = x by
    obtain ⟨b, hb, w, hw, rfl⟩ := this
    exact ⟨b, hb, w, hw, rfl, fun _ hfg => cauchyIntegral_lineMap hr hb hw hdisc hfg⟩
  rcases eq_or_ne x c with heq | hxc
  · subst x
    obtain ⟨b, hb⟩ := NormedSpace.sphere_nonempty (x := c) |>.mpr hr.le
    exact ⟨b, hb, 0, mem_ball_self zero_lt_one, lineMap_apply_zero c b⟩
  · -- Extend the radius through `x` to length `r`, then use the reciprocal as its coordinate.
    have hpos : 0 < dist x c := dist_pos.mpr hxc
    have hlt : dist x c < r := mem_ball.mp hx
    set b : ComplexSeparation d := lineMap c x ((r / dist x c : ℝ) : ℂ) with hb_def
    set w : ℂ := ↑(dist x c / r) with hw_def
    have hb : b ∈ sphere c r := by
      rw [mem_sphere, hb_def, dist_lineMap_left, dist_comm c x, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr.le hpos.le), div_mul_cancel₀ _ hpos.ne']
    have hw : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hw_def, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hpos.le hr.le)]
      exact (div_lt_one hr).mpr hlt
    refine ⟨b, hb, w, hw, ?_⟩
    have hmul : w * ((r / dist x c : ℝ) : ℂ) = 1 := by
      rw [hw_def, ← Complex.ofReal_mul, div_mul_div_cancel₀ hr.ne', div_self hpos.ne']
      exact Complex.ofReal_one
    rw [hb_def, lineMap_lineMap_right, hmul, lineMap_apply_one]

end EpsilonEridani.QFT.Lattice.Continuation
