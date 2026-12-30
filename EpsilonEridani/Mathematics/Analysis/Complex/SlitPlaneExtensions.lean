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
conjugation.
-/

public section

open Complex ComplexConjugate Set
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

variable {c s : ℝ} {z : ℂ}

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

end EpsilonEridani
