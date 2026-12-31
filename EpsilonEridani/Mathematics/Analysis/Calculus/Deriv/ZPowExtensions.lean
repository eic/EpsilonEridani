/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Multiplication of a differentiable function by an integral power

## Main statement

* `DifferentiableOn.sub_zpow_smul`: if `f` is differentiable on a set that does not contain `a`,
  then so is `z ↦ (z - a) ^ k • f z`.
-/

public section

/-- If `f` is differentiable on a set `s` that does not contain `a`, then so is
`z ↦ (z - a) ^ k • f z`, for every integer `k`. -/
theorem DifferentiableOn.sub_zpow_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {s : Set 𝕜} {a : 𝕜}
    (hf : DifferentiableOn 𝕜 f s) (ha : a ∉ s) (k : ℤ) :
    DifferentiableOn 𝕜 (fun z ↦ (z - a) ^ k • f z) s :=
  ((differentiableOn_id.sub_const a).zpow
    (.inl fun _ hz ↦ sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha))).smul hf
