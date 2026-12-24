/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Normed.Field.Lipschitz

/-!
# Closed right half-planes of `ℂ`

`reRetraction a`, which raises the real part of a point to `a` when it is smaller and keeps the
imaginary part, is the nearest-point retraction of `ℂ` onto the closed right half-plane
`{z | a ≤ z.re}`. It is `1`-Lipschitz, so a function that is `K`-Lipschitz on the half-plane
becomes, after precomposition with it, a `K`-Lipschitz function on all of `ℂ` that agrees with the
original on the half-plane.

This is how a function of a complex spin or Mellin variable that is only controlled on a right
half-plane, such as a Mellin moment continued to the right of its rightmost singularity, is turned
into a globally Lipschitz function without changing it where it is meaningful.

On the same half-plane, for `a > 0`, inversion is Lipschitz with constant `1 / a²`: this is
the case `f = id` of TauCeti's `LipschitzOnWith.inv_of_le_norm`, inversion on the elements of
norm at least `a` of a normed division ring, since `a ≤ Re z ≤ ‖z‖`.

## Main definitions

* `EpsilonEridani.reRetraction a`: the nearest-point retraction onto `{z | a ≤ z.re}`.

## Main statements

* `EpsilonEridani.reRetraction_of_le_re`, `EpsilonEridani.le_re_reRetraction`: the retraction
  fixes the half-plane and maps into it; `EpsilonEridani.reRetraction_eq_self_iff`: its fixed
  points are exactly the half-plane; `EpsilonEridani.reRetraction_of_re_le`: its value off it.
* `EpsilonEridani.lipschitzWith_reRetraction`: the retraction is `1`-Lipschitz.
* `LipschitzOnWith.comp_reRetraction`: a `K`-Lipschitz function on the half-plane
  precomposed with the retraction is `K`-Lipschitz on `ℂ`.
* `EpsilonEridani.norm_inv_sub_inv_le_of_le_re`: `‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ / a²` on the half-plane
  `a ≤ Re z`, for `a > 0`.
-/
public section

open Complex

namespace EpsilonEridani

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
@[simp]
theorem reRetraction_of_le_re {a : ℝ} {z : ℂ} (hz : a ≤ z.re) : reRetraction a z = z :=
  Complex.ext (by simpa using hz) (by simp)

/-- Off the half-plane the retraction raises the real part to `a` and keeps the imaginary part. -/
@[simp]
theorem reRetraction_of_re_le {a : ℝ} {z : ℂ} (hz : z.re ≤ a) : reRetraction a z = ⟨a, z.im⟩ :=
  Complex.ext (by simpa using hz) (by simp)

/-- The fixed points of the retraction are exactly the points of the half-plane. -/
theorem reRetraction_eq_self_iff {a : ℝ} {z : ℂ} : reRetraction a z = z ↔ a ≤ z.re := by
  refine ⟨fun h => ?_, reRetraction_of_le_re⟩
  rw [← h]
  exact le_re_reRetraction a z

/-- The retraction onto a closed right half-plane is `1`-Lipschitz. -/
theorem lipschitzWith_reRetraction (a : ℝ) : LipschitzWith 1 (reRetraction a) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_re_im, reRetraction_re, reRetraction_im]
  have h : (max a z.re - max a w.re) ^ 2 ≤ (z.re - w.re) ^ 2 := by
    rw [← sq_abs, ← sq_abs (z.re - w.re), max_comm a, max_comm a]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _) 2
  exact Real.sqrt_le_sqrt (by linarith)

/-- A function that is `K`-Lipschitz on the closed half-plane `a ≤ Re z` becomes `K`-Lipschitz on
all of `ℂ` after precomposition with `reRetraction a`; by `reRetraction_of_le_re` it is unchanged
on the half-plane. -/
theorem _root_.LipschitzOnWith.comp_reRetraction {E : Type*} [PseudoEMetricSpace E] {f : ℂ → E}
    {K : NNReal} {a : ℝ} (hf : LipschitzOnWith K f {z | a ≤ z.re}) :
    LipschitzWith K (f ∘ reRetraction a) := by
  have h := hf.comp (s := Set.univ) (lipschitzWith_reRetraction a).lipschitzOnWith
    (fun z _ => le_re_reRetraction a z)
  rw [mul_one, lipschitzOnWith_univ] at h
  exact h

/-- Inversion is Lipschitz with constant `1 / a²` on the closed half-plane `a ≤ Re z`, for
`a > 0`. -/
theorem norm_inv_sub_inv_le_of_le_re {a : ℝ} (ha : 0 < a) {z w : ℂ} (hz : a ≤ z.re)
    (hw : a ≤ w.re) : ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ / a ^ 2 := by
  have h := (LipschitzWith.id.lipschitzOnWith (s := {z : ℂ | a ≤ ‖z‖})).inv_of_le_norm
    (Real.toNNReal_pos.2 ha) fun z hz => by simpa [Real.coe_toNNReal _ ha.le] using hz
  have h' := h.dist_le_mul z (hz.trans (re_le_norm z)) w (hw.trans (re_le_norm w))
  simpa [dist_eq_norm, Real.coe_toNNReal _ ha.le, div_eq_inv_mul] using h'

end EpsilonEridani
