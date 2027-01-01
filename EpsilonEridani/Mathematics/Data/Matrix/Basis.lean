/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Matrix.Basis

/-!
# Single-entry matrices and entrywise extensionality

Linear maps on matrix families with finite row and column types are determined by
their values on families supported in a single matrix entry.
-/

public section

namespace EpsilonEridani

/-- Contracting a single-entry matrix with a weight function selects the weight at that entry. -/
theorem sum_matrix_single_mul {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [NonUnitalNonAssocSemiring R] (i : m) (j : n) (c : R) (w : m → n → R) :
    (∑ k, ∑ l, Matrix.single i j c k l * w k l) = c * w i j := by
  simp [Matrix.single_apply, ite_and]

/-- Linear maps out of matrix families are determined by families supported in a single matrix
entry, with arbitrary coefficients over the labels. -/
theorem ext_linearMap_matrixFamily {ι m n R M V : Type*}
    [Finite m] [Finite n] [DecidableEq m] [DecidableEq n] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    {f g : (ι → Matrix m n M) →ₗ[R] V}
    (h : ∀ a b (c : ι → M),
      f (fun i => Matrix.single a b (c i)) = g (fun i => Matrix.single a b (c i))) :
    f = g := by
  -- Only the matrix indices are expanded, so the label type can be infinite.
  let e : Matrix m n (ι → M) ≃ₗ[R] (ι → Matrix m n M) := Matrix.piLinearEquiv R
  apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
  apply Matrix.ext_linearMap
  intro a b
  apply LinearMap.ext
  intro c
  have hsingle : e (Matrix.single a b c) = fun i => Matrix.single a b (c i) := by
    funext i
    simp only [e, Matrix.piLinearEquiv_apply, AddEquiv.toFun_eq_coe, Matrix.piAddEquiv_apply]
    simpa only [LinearMap.coe_proj, Function.eval] using
      Matrix.map_single a b c (LinearMap.proj (R := R) i)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.singleLinearMap_apply,
    hsingle] using h a b c

end EpsilonEridani
