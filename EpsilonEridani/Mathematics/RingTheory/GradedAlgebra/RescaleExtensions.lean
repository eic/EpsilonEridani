/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Rescale
public import TauCeti.LinearAlgebra.End.DiagonalAction
import EpsilonEridani.Mathematics.LinearAlgebra.End.DiagonalActionExtensions

/-!
# Rescalings of a graded algebra as diagonal endomorphisms

Tau Ceti's `TauCeti.GradedAlgebra.rescale` multiplies the elements of degree `i` of a graded algebra
by `χ i`, for an additive character `χ` of the degrees. Its underlying linear map is the diagonal
endomorphism `DirectSum.IsInternal.diagonalAlgHom` with weights `χ`.

## Main statements

* `TauCeti.GradedAlgebra.toLinearMap_rescale`: the linear map underlying a rescaling.
-/

public section

open DirectSum

/-- The linear map underlying the rescaling of a graded algebra by an additive character `χ` is the
diagonal endomorphism with weights `χ`. -/
theorem TauCeti.GradedAlgebra.toLinearMap_rescale {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [DecidableEq ι] [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
    (χ : AddChar ι R) :
    (rescale 𝒜 χ).toAlgHom.toLinearMap = (Decomposition.isInternal 𝒜).diagonalAlgHom χ :=
  LinearMap.ext fun x => (decompose 𝒜).injective <| DirectSum.ext fun i => by simp
