/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cauchy's integral formula on complex lines

If `b` lies on the boundary of a ball with centre `c`, the complex affine map from `c` to `b`
maps the unit disc into the ball and its circle into the sphere. The values on that circle
recover the function along the disc by Mathlib's
`DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul`. Every point in the ball lies
in such a disc, so the sphere values determine the function throughout the ball.
-/

public section

namespace EpsilonEridani

open AffineMap Complex Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Cauchy's integral formula on the complex disc with centre `c` and boundary point `b`.
The integrand can use any function `g` agreeing with `f` on the sphere of the ambient ball. -/
theorem _root_.DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul_lineMap
    {f g : E → F} {c b : E} {r : ℝ} {w : ℂ} (hf : DiffContOnCl ℂ f (ball c r))
    (hr : 0 < r) (hb : b ∈ sphere c r) (hw : w ∈ ball (0 : ℂ) 1)
    (hfg : EqOn f g (sphere c r)) :
    ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), (z - w)⁻¹ • g (lineMap c b z)) =
      f (lineMap c b w) := by
  have hdist (z : ℂ) : dist (lineMap c b z) c = ‖z‖ * r :=
    (dist_lineMap_left c b z).trans (congrArg (‖z‖ * ·) ((dist_comm c b).trans (mem_sphere.mp hb)))
  have hmaps : MapsTo (lineMap c b) (ball (0 : ℂ) 1) (ball c r) := by
    intro z hz
    rw [mem_ball, hdist]
    exact mul_lt_of_lt_one_left hr (mem_ball_zero_iff.mp hz)
  have hline : DiffContOnCl ℂ (f ∘ lineMap c b) (ball (0 : ℂ) 1) :=
    hf.comp (lineMap c b).differentiable.diffContOnCl hmaps
  have htrace : EqOn (fun z : ℂ => (z - w)⁻¹ • g (lineMap c b z))
      (fun z => (z - w)⁻¹ • f (lineMap c b z)) (sphere 0 1) := by
    intro z hz
    have hboundary : lineMap c b z ∈ sphere c r := by
      rw [mem_sphere, hdist, mem_sphere_zero_iff_norm.mp hz, one_mul]
    exact congrArg ((z - w)⁻¹ • ·) (hfg hboundary).symm
  rw [circleIntegral.integral_congr zero_le_one htrace]
  exact hline.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

/-- Every point of an open ball in a nontrivial complex normed space lies in a complex disc
parametrised by the affine line map from the centre to a point on the sphere. -/
theorem exists_lineMap_eq_of_mem_ball [Nontrivial E] {c x : E} {r : ℝ} (hx : x ∈ ball c r) :
    ∃ b ∈ sphere c r, ∃ w ∈ ball (0 : ℂ) 1, lineMap c b w = x := by
  have hr : 0 < r := nonempty_ball.mp ⟨x, hx⟩
  rcases eq_or_ne x c with hxc | hxc
  · subst x
    obtain ⟨b, hb⟩ := NormedSpace.sphere_nonempty (x := c) |>.mpr hr.le
    exact ⟨b, hb, 0, mem_ball_self zero_lt_one, lineMap_apply_zero c b⟩
  · -- Extend the radius through `x` to length `r`, then use the reciprocal as its coordinate.
    have hpos : 0 < dist x c := dist_pos.mpr hxc
    let b := lineMap c x ((r / dist x c : ℝ) : ℂ)
    let w : ℂ := ↑(dist x c / r)
    have hb : b ∈ sphere c r := by
      simp only [b, mem_sphere, dist_lineMap_left, dist_comm c x]
      simp [abs_of_nonneg hr.le, abs_of_nonneg hpos.le, hpos.ne']
    have hw : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      simpa [w, abs_of_nonneg hr.le, abs_of_nonneg hpos.le] using
        (div_lt_one hr).mpr (mem_ball.mp hx)
    have hmul : w * ((r / dist x c : ℝ) : ℂ) = 1 := by
      dsimp [w]
      push_cast
      field_simp [hr.ne', hpos.ne']
    exact ⟨b, hb, w, hw, by simp only [b, lineMap_lineMap_right, hmul, lineMap_apply_one]⟩

/-- Each interior point `x` of a ball lies in a complex disc whose boundary lies on the sphere.
The disc is chosen from the geometry of the ball and `x`. For every `f` differentiable on the
ball and continuous on its closure, Cauchy's formula on that disc recovers `f x` from any
function agreeing with `f` on the sphere. -/
theorem exists_two_pi_i_inv_smul_circleIntegral_sub_inv_smul_eq_of_mem_ball [Nontrivial E]
    {c x : E} {r : ℝ} (hx : x ∈ ball c r) :
    ∃ b ∈ sphere c r, ∃ w ∈ ball (0 : ℂ) 1, lineMap c b w = x ∧
      ∀ f : E → F, DiffContOnCl ℂ f (ball c r) → ∀ g, EqOn f g (sphere c r) →
        ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, 1), (z - w)⁻¹ • g (lineMap c b z)) = f x := by
  have hr : 0 < r := nonempty_ball.mp ⟨x, hx⟩
  obtain ⟨b, hb, w, hw, rfl⟩ := exists_lineMap_eq_of_mem_ball hx
  exact ⟨b, hb, w, hw, rfl, fun _ hf _ hfg =>
    hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul_lineMap hr hb hw hfg⟩

end EpsilonEridani
