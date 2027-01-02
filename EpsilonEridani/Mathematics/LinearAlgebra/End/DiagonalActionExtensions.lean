/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.End.DiagonalAction
public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.DirectSum.Internal

/-!
# Diagonal endomorphisms of a graded module

Tau Ceti's `DirectSum.IsInternal.diagonalAlgHom` sends `t : ι → R` to the endomorphism of an
internal direct sum that multiplies the elements of the summand `V i` by `t i`. This file adds its
effect on homogeneous components and its homogeneity.

## Main statements

* `DirectSum.IsInternal.decompose_diagonalAlgHom`: the component in `V i` is multiplied by `t i`.
* `DirectSum.IsInternal.isHomogeneous_diagonalAlgHom`: diagonal endomorphisms preserve the degree.
-/

public section

namespace DirectSum.IsInternal

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {V : ι → Submodule R M} (hV : DirectSum.IsInternal V) (t : ι → R)

/-- Subtype-coercion form of `diagonalAlgHom_apply_of_mem`. -/
@[simp]
theorem diagonalAlgHom_coe {i : ι} (x : V i) : hV.diagonalAlgHom t (x : M) = t i • (x : M) :=
  hV.diagonalAlgHom_apply_of_mem t x.property

/-- The endomorphism `hV.diagonalAlgHom t` multiplies the component of degree `i` by `t i`. -/
@[simp]
theorem decompose_diagonalAlgHom [Decomposition V] (x : M) (i : ι) :
    decompose V (hV.diagonalAlgHom t x) i = t i • decompose V x i :=
  Subtype.ext <| by
    rw [← TauCeti.DirectSum.map_decompose_restrict V V (hV.diagonalAlgHom t) (fun j y hy => by
      simpa [hV.diagonalAlgHom_apply_of_mem t hy] using (V j).smul_mem (t j) hy) i x,
      diagonalAlgHom_coe, Submodule.coe_smul]

/-- The endomorphism `hV.diagonalAlgHom t` preserves the degree. -/
theorem isHomogeneous_diagonalAlgHom [AddZeroClass ι] :
    LinearMap.IsHomogeneous (hV.diagonalAlgHom t) V V 0 :=
  LinearMap.isHomogeneous_def.mpr fun i x hx => by
    simpa [hV.diagonalAlgHom_apply_of_mem t hx] using (V i).smul_mem (t i) hx

end DirectSum.IsInternal
