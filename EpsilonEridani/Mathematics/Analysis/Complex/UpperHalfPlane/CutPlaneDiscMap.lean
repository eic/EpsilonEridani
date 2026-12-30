/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.RCLike.Sqrt
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Cpow
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# A map of the doubly cut plane into the unit disc

For `a > 0` the function `h(z) = z / (a + √(a² - z²))`, with the principal square root, is
holomorphic in the complex plane with the cuts `(-∞, -a]` and `[a, ∞)`, and maps it into the closed
unit disc. On the open unit disc it inverts `z = 2 a h / (1 + h²)`.

## Main definitions

* `cutPlaneDiscMap a`: the function `z / (a + √(a² - z²))`.

## Main results

* `norm_cutPlaneDiscMap_le_one`: it is bounded by one.
* `mul_one_add_cutPlaneDiscMap_sq`: the quadratic equation `z (1 + h²) = 2 a h`.
* `cutPlaneDiscMap_two_mul_div_one_add_sq`: the value at `2 a h / (1 + h²)` is `h`, for `|h| < 1`.
* `differentiableAt_cutPlaneDiscMap`: it is holomorphic where `a² - z²` avoids the cut of the
  principal square root.
* `tendsto_cutPlaneDiscMap`: its boundary value on `[a, ∞)` from the upper half-plane is
  `(a + i √(x² - a²)) / x`, a point of the unit circle.
-/

public section

noncomputable section

namespace EpsilonEridani

open Complex Filter Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

variable {a : ℝ} {z : ℂ}

/-- The function `z / (a + √(a² - z²))`, with the principal square root. For `a > 0` it is
holomorphic on the plane with the cuts `(-∞, -a]` and `[a, ∞)`, where it is bounded by one
(`norm_cutPlaneDiscMap_le_one`), and it takes a point `x` of the right-hand cut, approached from
above, to the point `e^{iθ}` of the unit circle with `cos θ = a / x`. -/
def cutPlaneDiscMap (a : ℝ) (z : ℂ) : ℂ := z / (a + Complex.sqrt (a ^ 2 - z ^ 2))

theorem cutPlaneDiscMap_def (a : ℝ) (z : ℂ) :
    cutPlaneDiscMap a z = z / (a + Complex.sqrt (a ^ 2 - z ^ 2)) := (rfl)

@[simp]
theorem cutPlaneDiscMap_neg (a : ℝ) (z : ℂ) : cutPlaneDiscMap a (-z) = -cutPlaneDiscMap a z := by
  simp [cutPlaneDiscMap_def, neg_div]

@[simp]
theorem cutPlaneDiscMap_zero (a : ℝ) : cutPlaneDiscMap a 0 = 0 := by
  simp [cutPlaneDiscMap_def]

/-- The sum of a positive real number and a principal square root does not vanish. In particular the
denominator of `cutPlaneDiscMap a` has no zeros. -/
theorem ofReal_add_sqrt_ne_zero (ha : 0 < a) (z : ℂ) : (a + Complex.sqrt z : ℂ) ≠ 0 := fun h ↦ by
  have := congrArg re h
  rw [add_re, ofReal_re, zero_re] at this
  linarith [sqrt_re_nonneg z]

/-- The quadratic equation that inverts `cutPlaneDiscMap a`: `z (1 + h²) = 2 a h` for
`h = cutPlaneDiscMap a z`. -/
theorem mul_one_add_cutPlaneDiscMap_sq (ha : 0 < a) (z : ℂ) :
    z * (1 + cutPlaneDiscMap a z ^ 2) = 2 * a * cutPlaneDiscMap a z := by
  have hne := ofReal_add_sqrt_ne_zero ha (a ^ 2 - z ^ 2)
  have hsq := sq_sqrt (a ^ 2 - z ^ 2)
  rw [cutPlaneDiscMap_def]
  generalize Complex.sqrt (a ^ 2 - z ^ 2) = s at hne hsq ⊢
  field_simp
  linear_combination z * hsq

theorem norm_cutPlaneDiscMap_le_one (ha : 0 < a) (z : ℂ) : ‖cutPlaneDiscMap a z‖ ≤ 1 := by
  set s : ℂ := Complex.sqrt (a ^ 2 - z ^ 2) with hs
  have hsq : s ^ 2 = a ^ 2 - z ^ 2 := sq_sqrt _
  have hre : 0 ≤ s.re := sqrt_re_nonneg _
  -- `z² = (a - s) (a + s)`, and `a + s` is the larger factor because `Re s ≥ 0`
  have hle : ‖(a - s : ℂ)‖ ≤ ‖(a + s : ℂ)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, add_re, sub_im, add_im, ofReal_re,
      ofReal_im]
    nlinarith [mul_nonneg ha.le hre]
  have hz : ‖z‖ ^ 2 = ‖(a - s : ℂ)‖ * ‖(a + s : ℂ)‖ := by
    rw [← norm_pow, ← norm_mul]
    congr 1
    linear_combination hsq
  rw [cutPlaneDiscMap_def, ← hs, norm_div]
  refine div_le_one_of_le₀ ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) (norm_nonneg _)
  rw [hz, sq]
  gcongr

/-- On the open unit disc `cutPlaneDiscMap a` is a left inverse of `h ↦ 2 a h / (1 + h²)`. The
bound cannot be dropped, because `h` and `h⁻¹` have the same image. -/
theorem cutPlaneDiscMap_two_mul_div_one_add_sq (ha : 0 < a) {h : ℂ} (hh : ‖h‖ < 1) :
    cutPlaneDiscMap a (2 * a * h / (1 + h ^ 2)) = h := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hne : 1 + h ^ 2 ≠ 0 := fun h0 ↦ by
    have := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_pow, norm_neg, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg h) hh two_ne_zero).ne this
  have key := mul_one_add_cutPlaneDiscMap_sq ha (2 * a * h / (1 + h ^ 2))
  have hle := norm_cutPlaneDiscMap_le_one ha (2 * a * h / (1 + h ^ 2))
  generalize cutPlaneDiscMap a (2 * a * h / (1 + h ^ 2)) = k at key hle ⊢
  -- `h` and `k` solve the same quadratic equation, whose two roots have the product one
  have hmul : (k - h) * (1 - k * h) = 0 := by
    field_simp at key
    linear_combination -key
  refine sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right fun h1 ↦ ?_)
  have := congrArg norm (sub_eq_zero.mp h1)
  rw [norm_one, norm_mul] at this
  exact ((mul_le_of_le_one_left (norm_nonneg h) hle).trans_lt hh).ne' this

/-- `cutPlaneDiscMap a` is holomorphic where `a² - z²` avoids the cut of the principal square
root. -/
theorem differentiableAt_cutPlaneDiscMap (ha : 0 < a) (hz : (a ^ 2 - z ^ 2 : ℂ) ∈ slitPlane) :
    DifferentiableAt ℂ (cutPlaneDiscMap a) z := by
  have hsqrt : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sqrt (a ^ 2 - z ^ 2)) z := by
    fun_prop (disch := exact hz)
  exact differentiableAt_id.div (hsqrt.const_add _) (ofReal_add_sqrt_ne_zero ha _)

/-- The boundary value of `cutPlaneDiscMap a` on the right-hand cut from above, including the branch
point. -/
theorem tendsto_cutPlaneDiscMap (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    Tendsto (cutPlaneDiscMap a) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 ((a + √(x ^ 2 - a ^ 2) * I) / x)) := by
  have hr2 : (√(x ^ 2 - a ^ 2) : ℂ) ^ 2 = x ^ 2 - a ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (by gcongr))]
    push_cast
    ring
  have hne : (a + -(√(x ^ 2 - a ^ 2) * I) : ℂ) ≠ 0 := fun h ↦ ha.ne' (by
    simpa using congrArg re h)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans_le hx).ne'
  have hval : (x : ℂ) / (a + -(√(x ^ 2 - a ^ 2) * I)) = (a + √(x ^ 2 - a ^ 2) * I) / x := by
    rw [div_eq_div_iff hne hx0]
    linear_combination -hr2 + (√(x ^ 2 - a ^ 2) : ℂ) ^ 2 * I_sq
  rw [← hval]
  exact ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div
    ((tendsto_sqrt_sq_sub_sq ha hx).const_add _) hne).congr fun z ↦ (cutPlaneDiscMap_def a z).symm

end EpsilonEridani
