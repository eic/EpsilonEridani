/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Eigenvalues as roots of the characteristic polynomial of a matrix

This file extends `Mathlib.LinearAlgebra.Eigenspace.Charpoly`. There the eigenvalues of an
endomorphism are the roots of `LinearMap.charpoly`; here they are the roots of the characteristic
polynomial of its matrix in a given basis.

## Main results

- `Module.End.hasEigenvalue_iff_isRoot_charpoly_toMatrix`: the eigenvalues of an endomorphism are
  the roots of the characteristic polynomial of its matrix in any finite basis.
-/

public section

namespace Module.End

/-- The eigenvalues of an endomorphism are the roots of the characteristic polynomial of its matrix
in any finite basis. -/
theorem hasEigenvalue_iff_isRoot_charpoly_toMatrix {R M n : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Fintype n] [DecidableEq n] (b : Basis n R M) (f : End R M)
    (μ : R) : f.HasEigenvalue μ ↔ (LinearMap.toMatrix b b f).charpoly.IsRoot μ := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_toMatrix]

end Module.End
