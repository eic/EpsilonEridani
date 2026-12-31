/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Slices of a jointly smooth family on a product set

A family `f : E → F → G` that is jointly `C^n` on a product `s ×ˢ t` is `C^n` in its first variable
at each fixed value of the second, and the derivative in the first variable is continuous in the
second. The set `t` is arbitrary: in the applications to circle integrals it is a circle, which has
empty interior, so that the family is not smooth in a neighbourhood of the points of `s ×ˢ t`.

## Main statements

* `ContDiffOn.uncurry_right`: the slices `x ↦ f x y` are `C^n`.
* `ContDiffOn.differentiableAt_uncurry_right`: the slices `x ↦ f x y` are differentiable.
* `ContDiffOn.continuousOn_fderiv_uncurry_right`: `y ↦ fderiv 𝕜 (fun x ↦ f x y) x₀` is continuous.
-/

public section

open Set Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F → G} {s : Set E} {t : Set F}

/-- If `(x, y) ↦ f x y` is `C^n` on `s ×ˢ t`, then `x ↦ f x y` is `C^n` on `s` for every
`y ∈ t`. -/
theorem ContDiffOn.uncurry_right {n : WithTop ℕ∞} (hf : ContDiffOn 𝕜 n f.uncurry (s ×ˢ t)) {y : F}
    (hy : y ∈ t) : ContDiffOn 𝕜 n (fun x ↦ f x y) s :=
  hf.comp (contDiff_prodMk_left y).contDiffOn fun _ hx ↦ ⟨hx, hy⟩

/-- If `(x, y) ↦ f x y` is `C^n` on `s ×ˢ t` with `n ≠ 0` and `s` is a neighbourhood of `x₀`, then
`x ↦ f x y` is differentiable at `x₀` for every `y ∈ t`. -/
theorem ContDiffOn.differentiableAt_uncurry_right {n : WithTop ℕ∞}
    (hf : ContDiffOn 𝕜 n f.uncurry (s ×ˢ t)) {x₀ : E} (hs : s ∈ 𝓝 x₀) {y : F} (hy : y ∈ t)
    (hn : n ≠ 0) : DifferentiableAt 𝕜 (fun x ↦ f x y) x₀ :=
  ((hf.uncurry_right hy).contDiffAt hs).differentiableAt hn

/-- If `(x, y) ↦ f x y` is `C¹` on `s ×ˢ t` and `s` is a neighbourhood of `x₀`, then the derivative
of `x ↦ f x y` at `x₀` is continuous in `y ∈ t`. -/
theorem ContDiffOn.continuousOn_fderiv_uncurry_right (hf : ContDiffOn 𝕜 1 f.uncurry (s ×ˢ t))
    {x₀ : E} (hs : s ∈ 𝓝 x₀) : ContinuousOn (fun y ↦ fderiv 𝕜 (fun x ↦ f x y) x₀) t := by
  have h := ContDiffOn.fderiv_left (n := 0) isOpen_interior
    (by simpa using hf.mono (prod_mono_left interior_subset))
  exact h.continuousOn.comp (by fun_prop : Continuous fun y : F ↦ (x₀, y)).continuousOn
    fun y hy ↦ ⟨mem_interior_iff_mem_nhds.2 hs, hy⟩
