/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.ZeroSet

/-!
# Reflections in the directions of a plane

Let `e₁` and `e₂` be orthogonal vectors of square `-1` for a real symmetric bilinear form `g`. The
reflection in the direction at angle `φ / 2` in their plane turns the component of a vector in the
plane through a full circle as `φ` varies, so its pairings with fixed vectors are first-order
trigonometric polynomials in `φ`.

## Main statements

* `EpsilonEridani.halfAngleDirection e₁ e₂ φ = cos (φ / 2) e₁ + sin (φ / 2) e₂`.
* `LinearMap.BilinForm.apply_reflection_halfAngleDirection`: the pairing of the reflected vector
  with a fixed one, as a trigonometric polynomial in `φ`.
* `LinearMap.BilinForm.ae_apply_reflection_ne`: this pairing takes a given value only for a null set
  of `φ`, if both vectors have a nonzero component along `e₁`.
-/

public section

noncomputable section

open LinearMap (BilinForm)
open MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace EpsilonEridani

/-- The direction at angle `φ / 2` from `e₁` in the plane of `e₁` and `e₂`. -/
def halfAngleDirection (e₁ e₂ : V) (φ : ℝ) : V :=
  Real.cos (φ / 2) • e₁ + Real.sin (φ / 2) • e₂

theorem halfAngleDirection_def (e₁ e₂ : V) (φ : ℝ) :
    halfAngleDirection e₁ e₂ φ = Real.cos (φ / 2) • e₁ + Real.sin (φ / 2) • e₂ :=
  (rfl)

end EpsilonEridani

namespace LinearMap.BilinForm

open EpsilonEridani

/-- A direction in the plane of `e₁` and `e₂`, orthogonal vectors of square `-1`, has square
`-1`. -/
theorem apply_halfAngleDirection_self (g : BilinForm ℝ V) (hg : g.IsSymm) {e₁ e₂ : V}
    (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) (φ : ℝ) :
    g (halfAngleDirection e₁ e₂ φ) (halfAngleDirection e₁ e₂ φ) = -1 := by
  have h₂₁ : g e₂ e₁ = 0 := by rw [hg.eq, h₁₂]
  simp only [halfAngleDirection, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h₁, h₂, h₁₂, h₂₁]
  linear_combination -Real.cos_sq_add_sin_sq (φ / 2)

/-- The pairing of a vector `y`, reflected in the direction at angle `φ / 2`, with a vector
`w` is a first-order trigonometric polynomial in `φ`. -/
theorem apply_reflection_halfAngleDirection (g : BilinForm ℝ V) (hg : g.IsSymm) {e₁ e₂ : V}
    (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) (φ : ℝ) (y w : V) :
    g (g.reflection (halfAngleDirection e₁ e₂ φ) y) w =
      (g y w + g e₁ y * g e₁ w + g e₂ y * g e₂ w) +
        (g e₁ y * g e₁ w - g e₂ y * g e₂ w) * Real.cos φ +
        (g e₁ y * g e₂ w + g e₂ y * g e₁ w) * Real.sin φ := by
  rw [LinearMap.BilinForm.reflection_apply, g.apply_halfAngleDirection_self hg h₁ h₂ h₁₂]
  have hφ : φ = 2 * (φ / 2) := by ring
  have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    conv_lhs => rw [hφ, Real.cos_two_mul]
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    conv_lhs => rw [hφ, Real.sin_two_mul]
  rw [hc, hs]
  simp only [halfAngleDirection, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination 2 * g e₂ y * g e₂ w * Real.cos_sq_add_sin_sq (φ / 2)

/-- The pairing of a reflected vector with a fixed one takes any given value only for a null set
of angles, if both have a nonzero component along `e₁`. -/
theorem ae_apply_reflection_ne (g : BilinForm ℝ V) (hg : g.IsSymm) {e₁ e₂ : V} (h₁ : g e₁ e₁ = -1)
    (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) {y w : V} (hy : g e₁ y ≠ 0) (hw : g e₁ w ≠ 0) (c : ℝ) :
    ∀ᵐ φ : ℝ, g (g.reflection (halfAngleDirection e₁ e₂ φ) y) w ≠ c := by
  filter_upwards [ae_sq_add_mul_cos_add_mul_sin_ne
    (mul_sub_mul_ne_zero_or_mul_add_mul_ne_zero (c := g e₂ y) (d := g e₂ w) hy hw)
    (g y w + g e₁ y * g e₁ w + g e₂ y * g e₂ w - c) 0 0 0] with φ hφ h
  rw [g.apply_reflection_halfAngleDirection hg h₁ h₂ h₁₂] at h
  apply hφ
  linear_combination (g y w + g e₁ y * g e₁ w + g e₂ y * g e₂ w - c +
        (g e₁ y * g e₁ w - g e₂ y * g e₂ w) * Real.cos φ +
        (g e₁ y * g e₂ w + g e₂ y * g e₁ w) * Real.sin φ) * h

end LinearMap.BilinForm
