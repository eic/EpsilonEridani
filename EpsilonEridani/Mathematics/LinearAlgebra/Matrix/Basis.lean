/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Matrix.Basis

/-!
# Entrywise extensionality for maps out of matrix families

Linear maps on matrix families with finite row and column types are determined by
their values on families supported in a single matrix entry.
-/

public section

namespace EpsilonEridani

/-- Linear maps out of matrix families are determined by families supported in a single matrix
entry, with arbitrary coefficients over the labels. -/
theorem ext_linearMap_matrixFamily {ι m n R V : Type*}
    [Finite m] [Finite n] [DecidableEq m] [DecidableEq n] [Semiring R]
    [AddCommMonoid V] [Module R V] {f g : (ι → Matrix m n R) →ₗ[R] V}
    (h : ∀ a b (c : ι → R),
      f (fun i => c i • Matrix.single a b 1) = g (fun i => c i • Matrix.single a b 1)) :
    f = g := by
  -- Only the matrix indices are expanded, so the label type can be infinite.
  let e : Matrix m n (ι → R) ≃ₗ[R] (ι → Matrix m n R) := Matrix.piLinearEquiv R
  apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
  apply Matrix.ext_linearMap
  intro a b
  apply LinearMap.ext
  intro c
  have hsingle : e (Matrix.single a b c) = fun i => c i • Matrix.single a b 1 := by
    funext i
    simp only [e, Matrix.piLinearEquiv_apply, AddEquiv.toFun_eq_coe, Matrix.piAddEquiv_apply,
      Matrix.smul_single, smul_eq_mul, mul_one]
    simpa only [LinearMap.coe_proj, Function.eval] using
      Matrix.map_single a b c (LinearMap.proj (R := R) i)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.singleLinearMap_apply,
    hsingle] using h a b c

end EpsilonEridani
