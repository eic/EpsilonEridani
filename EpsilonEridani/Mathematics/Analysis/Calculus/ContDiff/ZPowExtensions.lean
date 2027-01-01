/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Multiplication of a jointly smooth family by an integral power

## Main statement

* `ContDiffOn.sub_zpow_smul`: if `(x, y) ↦ f x y` is `C^n` on a set `S`, where `y` lies in a normed
  division algebra, then so is `(x, y) ↦ (y - a) ^ k • f x y`, if `y ≠ a` on `S` or `0 ≤ k`. The set
  `S` need not be open or a product.
-/

public section

/-- If `(x, y) ↦ f x y` is `C^n` on a set `S`, then so is `(x, y) ↦ (y - a) ^ k • f x y`, for an
integer `k`, provided that the second coordinate avoids `a` on `S` or `k` is nonnegative. -/
theorem ContDiffOn.sub_zpow_smul {𝕜 𝕜' E G : Type*} [NontriviallyNormedField 𝕜]
    [NormedDivisionRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Module 𝕜' G] [IsBoundedSMul 𝕜' G]
    [IsScalarTower 𝕜 𝕜' G] {f : E → 𝕜' → G} {S : Set (E × 𝕜')} {a : 𝕜'} {n : WithTop ℕ∞} {k : ℤ}
    (hf : ContDiffOn 𝕜 n f.uncurry S)
    (hS : (∀ x ∈ S, x.2 ≠ a) ∨ 0 ≤ k) :
    ContDiffOn 𝕜 n (Function.uncurry fun x y ↦ (y - a) ^ k • f x y) S :=
  ((contDiffOn_snd.sub contDiffOn_const).zpow
    (hS.imp_left fun h x hx ↦ sub_ne_zero.2 (h x hx))).smul hf
