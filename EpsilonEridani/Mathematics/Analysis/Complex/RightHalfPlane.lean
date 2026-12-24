/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Closed right half-planes of `ℂ`

Two elementary facts about the closed right half-plane `{z | a ≤ z.re}`.

* On it, for `a > 0`, inversion is Lipschitz with constant `1 / a²`: every point has norm at least
  `a`.
* `reRetraction a`, which raises the real part of a point to `a` when it is smaller and keeps
  the imaginary part, is the nearest-point retraction of `ℂ` onto it. It is `1`-Lipschitz, so a
  function that is `K`-Lipschitz on the half-plane becomes, after precomposition with it, a
  `K`-Lipschitz function on all of `ℂ` that agrees with the original on the half-plane.

The second fact is how a function of a complex spin or Mellin variable that is only controlled on
a right half-plane, such as a Mellin moment continued to the right of its rightmost singularity,
is turned into a globally Lipschitz function without changing it where it is meaningful.

## Main definitions

* `EpsilonEridani.reRetraction a`: the nearest-point retraction onto `{z | a ≤ z.re}`.

## Main statements

* `EpsilonEridani.norm_inv_sub_inv_le_of_le_re`: `‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ / a²` on the half-plane.
* `EpsilonEridani.reRetraction_of_le_re`, `EpsilonEridani.le_re_reRetraction`: the retraction
  fixes the half-plane and maps into it.
* `EpsilonEridani.lipschitzWith_reRetraction`: the retraction is `1`-Lipschitz.
* `EpsilonEridani.lipschitzWith_comp_reRetraction`: a `K`-Lipschitz function on the half-plane
  precomposed with the retraction is `K`-Lipschitz on `ℂ`.
-/

public section

open Complex

namespace EpsilonEridani

/-- Inversion on the closed half-plane `a ≤ Re z`, `a > 0`, is Lipschitz with constant `1 / a²`. -/
theorem norm_inv_sub_inv_le_of_le_re {a : ℝ} (ha : 0 < a) {z w : ℂ} (hz : a ≤ z.re)
    (hw : a ≤ w.re) : ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ / a ^ 2 := by
  have hz' : a ≤ ‖z‖ := hz.trans (re_le_norm z)
  have hw' : a ≤ ‖w‖ := hw.trans (re_le_norm w)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (ha.trans_le hz')
  have hw0 : w ≠ 0 := norm_pos_iff.1 (ha.trans_le hw')
  rw [inv_sub_inv' hz0 hw0, norm_mul, norm_mul, norm_inv, norm_inv, norm_sub_rev]
  calc ‖z‖⁻¹ * ‖z - w‖ * ‖w‖⁻¹ = ‖z - w‖ / (‖z‖ * ‖w‖) := by field_simp
    _ ≤ ‖z - w‖ / a ^ 2 := by rw [sq]; gcongr

/-- The nearest-point retraction of `ℂ` onto the closed right half-plane `{z | a ≤ z.re}`: the
real part is raised to `a` when it is smaller, and the imaginary part is kept. -/
def reRetraction (a : ℝ) (z : ℂ) : ℂ :=
  ⟨max a z.re, z.im⟩

@[simp]
theorem reRetraction_re (a : ℝ) (z : ℂ) : (reRetraction a z).re = max a z.re :=
  (rfl)

@[simp]
theorem reRetraction_im (a : ℝ) (z : ℂ) : (reRetraction a z).im = z.im :=
  (rfl)

/-- The retraction maps into the half-plane. -/
theorem le_re_reRetraction (a : ℝ) (z : ℂ) : a ≤ (reRetraction a z).re := by
  simp

/-- The retraction fixes every point of the half-plane. -/
theorem reRetraction_of_le_re {a : ℝ} {z : ℂ} (hz : a ≤ z.re) : reRetraction a z = z :=
  Complex.ext (by simpa using hz) (by simp)

/-- The retraction onto a closed right half-plane is `1`-Lipschitz. -/
theorem lipschitzWith_reRetraction (a : ℝ) : LipschitzWith 1 (reRetraction a) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_re_im, dist_eq_re_im, reRetraction_re, reRetraction_re,
    reRetraction_im, reRetraction_im]
  have h : (max a z.re - max a w.re) ^ 2 ≤ (z.re - w.re) ^ 2 := by
    rw [← sq_abs, ← sq_abs (z.re - w.re), max_comm a, max_comm a]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _) 2
  exact Real.sqrt_le_sqrt (by linarith)

/-- A function that is `K`-Lipschitz on the closed half-plane `a ≤ Re z` becomes `K`-Lipschitz on
all of `ℂ` after precomposition with `reRetraction a`; by `reRetraction_of_le_re` it is unchanged
on the half-plane. -/
theorem lipschitzWith_comp_reRetraction {E : Type*} [PseudoEMetricSpace E] {f : ℂ → E}
    {K : NNReal} {a : ℝ} (hf : LipschitzOnWith K f {z | a ≤ z.re}) :
    LipschitzWith K (f ∘ reRetraction a) := by
  have h := hf.comp (s := Set.univ) (lipschitzWith_reRetraction a).lipschitzOnWith
    (fun z _ => le_re_reRetraction a z)
  rw [mul_one, lipschitzOnWith_univ] at h
  exact h

end EpsilonEridani
