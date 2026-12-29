/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Matrix.Basis

/-!
# Extensionality for linear maps on matrix families

For a family of finite matrices, a linear map is determined by its values on families
supported at a single common matrix entry.
-/

public section

namespace EpsilonEridani

/-- Linear maps on families of finite matrices agree if they agree on all families
supported at a single common matrix entry. -/
theorem matrixFamily_ext {ι m n R M V : Type*}
    [Finite m] [Finite n] [DecidableEq m] [DecidableEq n] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    {f g : (ι → Matrix m n M) →ₗ[R] V}
    (h : ∀ a b (c : ι → M), f (fun i => Matrix.single a b (c i)) =
      g (fun i => Matrix.single a b (c i))) : f = g := by
  let e : Matrix m n (ι → M) ≃ₗ[R] (ι → Matrix m n M) := Matrix.piLinearEquiv R
  apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
  apply Matrix.ext_linearMap
  intro a b
  apply LinearMap.ext
  intro c
  have hsingle : e (Matrix.single a b c) = fun i => Matrix.single a b (c i) := by
    funext i
    simp only [e, Matrix.piLinearEquiv_apply, AddEquiv.toFun_eq_coe, Matrix.piAddEquiv_apply]
    exact Matrix.map_single a b c (LinearMap.proj (R := R) i)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.singleLinearMap_apply,
    hsingle] using h a b c

end EpsilonEridani
