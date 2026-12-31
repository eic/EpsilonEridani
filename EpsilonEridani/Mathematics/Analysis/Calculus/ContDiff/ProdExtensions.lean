/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Jointly smooth families on a product set

Rules for a family `f : E → F → G` that is jointly `C^n` on a set `S ⊆ E × F`. When `S` is a product
`s ×ˢ t`, the family is `C^n` in its first variable at each fixed value of the second. If moreover
`n = 1` and `s` is open, its derivative in the first variable is jointly continuous. When
the second variable lies in a normed field and avoids a point `a` on `S`, multiplication by an
integral power of `y - a` preserves the joint smoothness.

The hypotheses only require smoothness on the set `S`, not on a neighbourhood of it. In the
applications to circle integrals the second factor of `S = s ×ˢ t` is a circle, and nothing is
assumed off the circle.

## Main statements

* `ContDiffOn.uncurry_right`: the slices `x ↦ f x y` are `C^n` on `s`.
* `ContDiffOn.differentiableOn_uncurry_right`: for `n = 1`, the slices are differentiable on `s`.
* `ContDiffOn.continuousOn_fderiv_uncurry`: for `n = 1` and `s` open, the derivative in the first
  variable is continuous on `s ×ˢ t`.
* `ContDiffOn.sub_zpow_smul`: `(x, y) ↦ (y - a) ^ k • f x y` is `C^n` on `S` if `y ≠ a` on `S`.
-/

public section

open Set

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F → G} {s : Set E} {t : Set F}

/-- If `(x, y) ↦ f x y` is `C^n` on `s ×ˢ t`, then `x ↦ f x y` is `C^n` on `s` for every `y ∈ t`.

This is the version within a product set of Tau Ceti's `TauCeti.contDiffOn_comp_prodMk_left`, which
assumes smoothness in a neighbourhood of every point of `s ×ˢ t`. -/
theorem ContDiffOn.uncurry_right {n : WithTop ℕ∞}
    (hf : ContDiffOn 𝕜 n f.uncurry (s ×ˢ t)) {y : F} (hy : y ∈ t) :
    ContDiffOn 𝕜 n (fun x ↦ f x y) s :=
  hf.comp (contDiff_prodMk_left y).contDiffOn fun _ hx ↦ ⟨hx, hy⟩

/-- If `(x, y) ↦ f x y` is `C¹` on `s ×ˢ t`, then `x ↦ f x y` is differentiable on `s` for every
`y ∈ t`. -/
theorem ContDiffOn.differentiableOn_uncurry_right (hf : ContDiffOn 𝕜 1 f.uncurry (s ×ˢ t)) {y : F}
    (hy : y ∈ t) : DifferentiableOn 𝕜 (fun x ↦ f x y) s :=
  (hf.uncurry_right hy).differentiableOn one_ne_zero

/-- If `(x, y) ↦ f x y` is `C¹` on `s ×ˢ t` with `s` open, then the derivative of `f` in the first
variable is continuous on `s ×ˢ t`. -/
theorem ContDiffOn.continuousOn_fderiv_uncurry (hf : ContDiffOn 𝕜 1 f.uncurry (s ×ˢ t))
    (hs : IsOpen s) : ContinuousOn (fun x : E × F ↦ fderiv 𝕜 (fun x' ↦ f x' x.2) x.1) (s ×ˢ t) :=
  (ContDiffOn.fderiv_left (n := 0) hs (by simpa only [zero_add] using hf)).continuousOn

/-- If `(x, y) ↦ f x y` is `C^n` on a set on which the second coordinate avoids `a`, then so is
`(x, y) ↦ (y - a) ^ k • f x y`, for every integer `k`. -/
theorem ContDiffOn.sub_zpow_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G] {f : E → 𝕜' → G} {S : Set (E × 𝕜')} {a : 𝕜'}
    {n : WithTop ℕ∞} (hf : ContDiffOn 𝕜 n f.uncurry S) (hS : ∀ x ∈ S, x.2 ≠ a) (k : ℤ) :
    ContDiffOn 𝕜 n (Function.uncurry fun x y ↦ (y - a) ^ k • f x y) S :=
  ((contDiffOn_snd.sub contDiffOn_const).zpow (.inl fun x hx ↦ sub_ne_zero.2 (hS x hx))).smul hf
