/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Dual.CutoffEndpoint
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.Basic

/-!
# Common-coordinate staple paths

The common-coordinate cutoff moves each field endpoint separately to a prescribed linear level
set when `f n ≠ 0`. Use it when the far segment must stay in that level set at finite cutoff, for
example for a transverse rung between light-front field points. If `f n = 0`, both legs collapse.
-/

public section

namespace EpsilonEridani.Particles.Parton.TMD.LinkPath

open GaugeLink

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A staple whose legs end at the same coordinate `Λ` of the cutoff form `f` when `f n ≠ 0`.
The two far endpoints are computed separately from the field points. If `f n = 0`,
the corners are `[x, x, y, y]`. -/
noncomputable def staplePathAtCutoff (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) : List V :=
  staplePath (((Λ - f x) / f n) • n) (f.cutoffEndpoint n Λ y - f.cutoffEndpoint n Λ x) x y

theorem staplePathAtCutoff_def (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    staplePathAtCutoff f n Λ x y =
      staplePath (((Λ - f x) / f n) • n) (f.cutoffEndpoint n Λ y - f.cutoffEndpoint n Λ x) x y :=
  (rfl)

/-- The corners of the common-cutoff staple are the field points and their far endpoints. -/
theorem staplePathAtCutoff_eq_list (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    staplePathAtCutoff f n Λ x y = [x, f.cutoffEndpoint n Λ x, f.cutoffEndpoint n Λ y, y] := by
  simp [staplePathAtCutoff_def, staplePath_def, Module.Dual.cutoffEndpoint_def]

/-- Reversing the common-cutoff staple exchanges its field points. -/
@[simp]
theorem listReverse_staplePathAtCutoff (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    (staplePathAtCutoff f n Λ x y).reverse = staplePathAtCutoff f n Λ y x := by
  simp [staplePathAtCutoff_eq_list]

/-- Exchanging the field points inverts the common-cutoff staple link. -/
theorem pathLink_staplePathAtCutoff_swap_eq_inv {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    W.pathLink (staplePathAtCutoff f n Λ y x) =
      (W.pathLink (staplePathAtCutoff f n Λ x y))⁻¹ := by
  rw [← listReverse_staplePathAtCutoff, GaugeLink.pathLink_reverse]

/-- The common-cutoff staple link is the ordered product of the outgoing leg, the link
between the far endpoints, and the returning leg. -/
theorem pathLink_staplePathAtCutoff {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    W.pathLink (staplePathAtCutoff f n Λ x y) =
      W x (f.cutoffEndpoint n Λ x) *
        W (f.cutoffEndpoint n Λ x) (f.cutoffEndpoint n Λ y) * W (f.cutoffEndpoint n Λ y) y := by
  rw [staplePathAtCutoff_def, GaugeLink.pathLink_staplePath, GaugeLink.transverseLink_def,
    ← Module.Dual.cutoffEndpoint_def, add_sub_cancel]

/-- Gauge transformations act on a common-cutoff staple link at its field endpoints. -/
@[simp]
theorem pathLink_staplePathAtCutoff_smul {G : Type*} [Group G]
    (Ω : V → G) (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    (Ω • W).pathLink (staplePathAtCutoff f n Λ x y) =
      Ω x * W.pathLink (staplePathAtCutoff f n Λ x y) * (Ω y)⁻¹ := by
  rw [staplePathAtCutoff_def, GaugeLink.pathLink_staplePath_smul]

/-- In axial gauge the two legs of the common-cutoff staple have trivial links. -/
theorem staplePathAtCutoff_legs_eq_one {G : Type*} [Group G]
    {W : GaugeLink V G} {n : V} (hW : W.IsAxialGauge n)
    (f : Module.Dual ℝ V) (Λ : ℝ) (x y : V) :
    W x (f.cutoffEndpoint n Λ x) = 1 ∧ W (f.cutoffEndpoint n Λ y) y = 1 := by
  simpa only [Module.Dual.cutoffEndpoint_def] using
    hW.stapleLegs_eq_one ((Λ - f x) / f n) ((Λ - f y) / f n) x y

/-- In axial gauge the common-cutoff staple reduces to the link between the two computed far
endpoints. -/
theorem pathLink_staplePathAtCutoff_of_isAxialGauge {G : Type*} [Group G]
    {W : GaugeLink V G} {n : V} (hW : W.IsAxialGauge n)
    (f : Module.Dual ℝ V) (Λ : ℝ) (x y : V) :
    W.pathLink (staplePathAtCutoff f n Λ x y) =
      W (f.cutoffEndpoint n Λ x) (f.cutoffEndpoint n Λ y) := by
  obtain ⟨hx, hy⟩ := staplePathAtCutoff_legs_eq_one hW f Λ x y
  rw [pathLink_staplePathAtCutoff, hx, hy, one_mul, mul_one]

/-- If the field points have the same cutoff coordinate, both legs have the same displacement. -/
theorem staplePathAtCutoff_eq_cutoffPath_stapleFuture (f : Module.Dual ℝ V) (n : V)
    (Λ : ℝ) {x y : V} (h : f x = f y) :
    staplePathAtCutoff f n Λ x y = stapleFuture.cutoffPath n ((Λ - f x) / f n) x y := by
  simp only [staplePathAtCutoff_eq_list, cutoffPath_stapleFuture, staplePath_def,
    Module.Dual.cutoffEndpoint_def, h]
  abel_nf

/-- If the direction lies in the kernel of the cutoff form, the staple link is the straight link. -/
@[simp]
theorem pathLink_staplePathAtCutoff_of_apply_eq_zero {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) (hn : f n = 0) :
    W.pathLink (staplePathAtCutoff f n Λ x y) = W x y := by
  simp [pathLink_staplePathAtCutoff, hn]

/-- With the rung omitted, the two far endpoints retain their gauge factors between the legs. -/
theorem staplePathAtCutoff_leg_mul_leg_smul {G : Type*} [Group G]
    (Ω : V → G) (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    (Ω • W) x (f.cutoffEndpoint n Λ x) * (Ω • W) (f.cutoffEndpoint n Λ y) y =
      Ω x * (W x (f.cutoffEndpoint n Λ x) *
        ((Ω (f.cutoffEndpoint n Λ x))⁻¹ * Ω (f.cutoffEndpoint n Λ y)) *
        W (f.cutoffEndpoint n Λ y) y) * (Ω y)⁻¹ := by
  simp only [GaugeLink.smul_apply, mul_assoc]

end EpsilonEridani.Particles.Parton.TMD.LinkPath
