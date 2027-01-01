/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Jointly smooth families on a product set

Rules for a family `f : E → F → G` that is jointly `C^n` on a product set `s ×ˢ t`. The family is
`C^n` in its first variable at each fixed value of the second. For `n = 1` the derivative in the
first variable is jointly continuous on the product of the interior of `s` and `t`.

The hypotheses only require smoothness on the set `s ×ˢ t`, not on a neighbourhood of it. In the
applications to circle integrals the second factor is a circle, and nothing is assumed off the
circle.

## Main statements

* `ContDiffOn.uncurry_right`: the slices `x ↦ f x y` are `C^n` on `s`.
* `ContDiffOn.differentiableOn_and_continuousOn_fderiv_left`: a jointly `C¹` family on `s ×ˢ t` is
  differentiable in `x` in the interior of `s`, with a jointly continuous derivative.
* `ContinuousOn.fderiv_left_slice` and `ContDiffOn.continuousOn_fderiv_left_slice`: the derivative
  in `x` is continuous in `y` on `t`, from joint continuity of the derivative on `s ×ˢ t`, resp.
  from joint `C¹` smoothness when `s` is a neighbourhood of `x`.
-/

public section

open Set Topology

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

/-- If `(x, y) ↦ f x y` is `C¹` on `s ×ˢ t`, then `x ↦ f x y` is differentiable on the interior of
`s` for every `y ∈ t`, and its derivative is continuous on `interior s ×ˢ t` as a function of
`(x, y)`. These are the hypotheses under which a family is differentiated under an integral sign
over a compact set, at a point of which `s` is a neighbourhood. -/
theorem ContDiffOn.differentiableOn_and_continuousOn_fderiv_left
    (hf : ContDiffOn 𝕜 1 f.uncurry (s ×ˢ t)) :
    (∀ y ∈ t, DifferentiableOn 𝕜 (fun x ↦ f x y) (interior s)) ∧
      ContinuousOn (fun x : E × F ↦ fderiv 𝕜 (fun x' ↦ f x' x.2) x.1) (interior s ×ˢ t) :=
  ⟨fun _ hy ↦ (hf.uncurry_right hy).differentiableOn_one.mono interior_subset,
    (ContDiffOn.fderiv_left (n := 0) isOpen_interior (by
      simpa only [zero_add] using hf.mono (prod_mono_left interior_subset))).continuousOn⟩

omit [NormedSpace 𝕜 F] in
/-- If the derivative of `f` in the first variable is continuous on `s ×ˢ t`, then it is continuous
in the second variable on the slice through any point of `s`. This is the slice of the jointly
continuous derivative, through `x`, in the second variable. -/
theorem ContinuousOn.fderiv_left_slice
    (h : ContinuousOn (fun x : E × F ↦ fderiv 𝕜 (fun x' ↦ f x' x.2) x.1) (s ×ˢ t)) {x : E}
    (hx : x ∈ s) : ContinuousOn (fun y ↦ fderiv 𝕜 (fun x' ↦ f x' y) x) t :=
  ContinuousOn.uncurry_left (f := fun x' y ↦ fderiv 𝕜 (fun x'' ↦ f x'' y) x') x hx h

/-- If `(x, y) ↦ f x y` is `C¹` on `s ×ˢ t` and `s` is a neighbourhood of `x`, then the derivative
of `x ↦ f x y` at `x` is continuous in `y` on `t`. -/
theorem ContDiffOn.continuousOn_fderiv_left_slice (hf : ContDiffOn 𝕜 1 f.uncurry (s ×ˢ t))
    {x : E} (hx : s ∈ 𝓝 x) : ContinuousOn (fun y ↦ fderiv 𝕜 (fun x' ↦ f x' y) x) t :=
  hf.differentiableOn_and_continuousOn_fderiv_left.2.fderiv_left_slice
    (mem_interior_iff_mem_nhds.2 hx)
