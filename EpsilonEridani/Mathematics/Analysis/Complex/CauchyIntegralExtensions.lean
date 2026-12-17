/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Cauchy's integral formula on complex lines

If `b` lies on the boundary of a ball with centre `c`, the complex affine map from `c` to `b`
maps the unit disc into the ball and its circle into the sphere. The values on that circle
recover the function along the disc by Mathlib's
`DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul`.
-/

public section

namespace EpsilonEridani

open AffineMap Complex Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Cauchy's integral formula on the complex disc with centre `c` and boundary point `b`.
The integrand can use any function `g` agreeing with `f` on the sphere of the ambient ball. -/
theorem cauchyIntegral_lineMap {f g : E → F} {c b : E} {r : ℝ} {w : ℂ}
    (hr : 0 < r) (hb : b ∈ sphere c r) (hw : w ∈ ball (0 : ℂ) 1)
    (hf : DiffContOnCl ℂ f (ball c r)) (hfg : EqOn f g (sphere c r)) :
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

end EpsilonEridani
