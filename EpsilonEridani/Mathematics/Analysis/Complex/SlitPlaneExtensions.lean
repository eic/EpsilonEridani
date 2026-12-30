/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Rotations and reflections of the complex slit plane

Multiplication by `-I` takes the complement of the closed negative imaginary axis into the
complex slit plane. Points off that axis stay nonzero under nonnegative imaginary shifts.

The reflection `z ↦ c - z` in a real number `c` takes the plane with the cut `[c, ∞)`, called
`rightCutPlane c` here, onto the slit plane. This plane is open, preconnected and invariant under
conjugation, and near each of its points the distance to a point `s ≥ c` of the cut is at least a
fixed multiple of `|s|` (`exists_pos_mul_abs_le_norm_ofReal_sub`).
-/

public section

open Complex ComplexConjugate Filter Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace EpsilonEridani

/-- Multiplication by `-I` places `w` in the slit plane exactly when `w` lies off the closed
negative imaginary axis. -/
theorem neg_I_mul_mem_slitPlane_iff {w : ℂ} : -I * w ∈ slitPlane ↔
    0 < w.im ∨ w.re ≠ 0 := by
  simp [mem_slitPlane_iff]

/-- A point off the closed negative imaginary axis stays nonzero after addition of a
nonnegative imaginary shift. -/
theorem add_ofReal_mul_I_ne_zero_of_neg_I_mul_mem_slitPlane {w : ℂ}
    (hw : -I * w ∈ slitPlane) {ε : ℝ} (hε : 0 ≤ ε) : w + (ε : ℂ) * I ≠ 0 := by
  intro he
  exact mem_slitPlane_iff_add_ofReal_ne_zero.mp hw ε hε (by
    linear_combination -I * he + (ε : ℂ) * I_sq)

/-! ### The plane with a cut to the right -/

variable {c s : ℝ} {w z : ℂ}

/-- The complex plane without the cut `[c, ∞)` along the real axis: the points `z` for which `c - z`
lies in the slit plane. -/
noncomputable def rightCutPlane (c : ℝ) : Set ℂ := Homeomorph.subLeft (c : ℂ) ⁻¹' slitPlane

theorem rightCutPlane_def (c : ℝ) : rightCutPlane c = (fun z : ℂ ↦ (c - z : ℂ)) ⁻¹' slitPlane :=
  (rfl)

/-- The point `c - z` avoids the cut of the principal logarithm exactly when `z` avoids the cut
`[c, ∞)`. -/
theorem ofReal_sub_mem_slitPlane_iff : (c - z : ℂ) ∈ slitPlane ↔ z ∈ rightCutPlane c := Iff.rfl

theorem mem_rightCutPlane : z ∈ rightCutPlane c ↔ z.im ≠ 0 ∨ z.re < c := by
  rw [← ofReal_sub_mem_slitPlane_iff, mem_slitPlane_iff, or_comm]
  simp

/-- The plane grows when the cut is shortened. -/
@[gcongr]
theorem rightCutPlane_mono {c' : ℝ} (h : c ≤ c') : rightCutPlane c ⊆ rightCutPlane c' :=
  fun _ hz ↦ mem_rightCutPlane.mpr ((mem_rightCutPlane.mp hz).imp_right h.trans_lt')

/-- The real points outside the cut are those below its end point. -/
@[simp]
theorem ofReal_mem_rightCutPlane : (s : ℂ) ∈ rightCutPlane c ↔ s < c := by
  simp [mem_rightCutPlane]

/-- The origin lies outside the cut when the end point of the cut is positive. -/
@[simp]
theorem zero_mem_rightCutPlane : (0 : ℂ) ∈ rightCutPlane c ↔ 0 < c := by
  simp [mem_rightCutPlane]

@[simp]
theorem conj_mem_rightCutPlane : conj z ∈ rightCutPlane c ↔ z ∈ rightCutPlane c := by
  rw [← ofReal_sub_mem_slitPlane_iff, ← ofReal_sub_mem_slitPlane_iff, ← conj_mem_slitPlane, map_sub,
    conj_conj, conj_ofReal]

theorem upperHalfPlaneSet_subset_rightCutPlane : upperHalfPlaneSet ⊆ rightCutPlane c :=
  fun _ hz ↦ mem_rightCutPlane.mpr (Or.inl (ne_of_gt hz))

theorem isOpen_rightCutPlane (c : ℝ) : IsOpen (rightCutPlane c) :=
  isOpen_slitPlane.preimage (Homeomorph.continuous _)

theorem isPreconnected_rightCutPlane (c : ℝ) : IsPreconnected (rightCutPlane c) :=
  (Homeomorph.isPreconnected_preimage _).mpr
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- A point outside the cut differs from every point of the cut. -/
theorem ofReal_sub_ne_zero_of_mem_rightCutPlane (hz : z ∈ rightCutPlane c) (hs : c ≤ s) :
    (s - z : ℂ) ≠ 0 := by
  rintro h
  rw [← sub_eq_zero.mp h, ofReal_mem_rightCutPlane] at hz
  exact hz.not_ge hs

/-- Near a point outside the cut the distance to the point `s` of the cut is at least a fixed
multiple of `|s|`, uniformly in `s`. This is
`TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add` for the reflected plane. -/
theorem exists_pos_mul_abs_le_norm_ofReal_sub (hw : w ∈ rightCutPlane c) :
    ∃ k > 0, ∀ᶠ z in 𝓝 w, ∀ s : ℝ, c ≤ s → k * |s| ≤ ‖(s - z : ℂ)‖ := by
  obtain ⟨d, hd, hbound⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add
    (ofReal_sub_mem_slitPlane_iff.mpr hw)
  refine ⟨d / (1 + |c|), by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds w hd] with z hz s hs
  have hmem : (c - z : ℂ) ∈ Metric.ball (c - w : ℂ) d := by
    rwa [Metric.mem_ball, dist_sub_left]
  have hsc := sub_nonneg.mpr hs
  have hx := hbound _ hmem (s - c).toNNReal
  have hs' : (c - z + ((s - c : ℝ) : ℂ) : ℂ) = s - z := by push_cast; ring
  rw [Real.coe_toNNReal _ hsc, hs'] at hx
  have habs : |s| ≤ (1 + |c|) * (1 + (s - c)) := by
    have h₁ : |s| ≤ |s - c| + |c| := by simpa using abs_add_le (s - c) c
    rw [abs_of_nonneg hsc] at h₁
    nlinarith [mul_nonneg (abs_nonneg c) hsc]
  calc d / (1 + |c|) * |s| ≤ d / (1 + |c|) * ((1 + |c|) * (1 + (s - c))) := by gcongr
    _ = d * (1 + (s - c)) := by field_simp
    _ ≤ ‖(s - z : ℂ)‖ := hx

end EpsilonEridani
