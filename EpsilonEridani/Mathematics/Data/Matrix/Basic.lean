/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# The algebra map into matrices as a scalar matrix

The algebra map `R → Matrix n n α` of `Matrix.instAlgebra` is the scalar matrix of the algebra map
`R → α` (`Matrix.algebraMap_eq_scalar`); over `α` itself it is `Matrix.scalar n`
(`Matrix.algebraMap_self_eq_scalar`). Mathlib records the same map as a diagonal matrix
(`Matrix.algebraMap_eq_diagonal`); these forms let a statement written with `Matrix.scalar` be
matched against a general-algebra lemma written with `algebraMap` by rewriting.
-/

public section

namespace Matrix

variable {n R α : Type*} [Fintype n] [DecidableEq n]

/-- The algebra map into `Matrix n n α` is the scalar matrix of the algebra map into `α`. -/
theorem algebraMap_eq_scalar [CommSemiring R] [Semiring α] [Algebra R α] (r : R) :
    algebraMap R (Matrix n n α) r = scalar n (algebraMap R α r) :=
  rfl

/-- The algebra map from `α` into `Matrix n n α` is `Matrix.scalar n`. -/
theorem algebraMap_self_eq_scalar [CommSemiring α] (a : α) :
    algebraMap α (Matrix n n α) a = scalar n a := by
  rw [algebraMap_eq_scalar, Algebra.algebraMap_self_apply]

end Matrix
