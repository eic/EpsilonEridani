/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Fermions.Dirac.Basic

/-!
# Extensions of the Dirac fermions

The space `Fermion.Dirac` of Dirac spinors is finite-dimensional over `ℂ`, as witnessed by
Physlib's chiral basis `Fermion.Dirac.chiralBasis`, and has dimension four (`finrank_eq_four`).
Exposing this as an instance lets the
`finrank` and `trace` API of Mathlib apply to Dirac spinors and their endomorphisms without
re-deriving it. The chiral basis also gives the coordinate formula and a conjugate-linear
adjoint equivalence on Dirac endomorphisms.
-/

public section

namespace Fermion
namespace Dirac

/-- The Dirac spinors form a finite-dimensional complex vector space, with the chiral basis. -/
instance : Module.Finite ℂ Dirac :=
  .of_basis chiralBasis

/-- The Dirac spinors form a four-dimensional complex vector space. -/
@[simp]
theorem finrank_eq_four : Module.finrank ℂ Dirac = 4 := by
  rw [Module.finrank_eq_card_basis chiralBasis, Fintype.card_fin]

end Dirac
end Fermion

namespace EpsilonEridani

open Fermion Fermion.Dirac Matrix

/-- The chiral coordinate of a Dirac endomorphism is the corresponding row of its matrix. -/
theorem _root_.Module.End.chiralBasis_coord_comp (A : Module.End ℂ Dirac) (i : Fin 4) :
    chiralBasis.coord i ∘ₗ A =
      ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j • chiralBasis.coord j := by
  apply chiralBasis.ext
  intro j
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finsupp.single_apply]

/-- The conjugate-linear adjoint equivalence on Dirac endomorphisms for the Hermitian
product in which the chiral basis is orthonormal. It is the ordinary conjugate transpose in
that basis, with no `γ⁰` factors. -/
noncomputable def chiralAdjoint : Module.End ℂ Dirac ≃ₗ⋆[ℂ] Module.End ℂ Dirac :=
  ((LinearMap.toMatrix chiralBasis chiralBasis).trans
    (Matrix.conjTransposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ)).trans
    (LinearMap.toMatrix chiralBasis chiralBasis).symm

/-- In the chiral basis the adjoint is represented by the conjugate transpose. -/
@[simp]
theorem _root_.Module.End.toMatrix_chiralAdjoint (A : Module.End ℂ Dirac) :
    LinearMap.toMatrix chiralBasis chiralBasis (chiralAdjoint A) =
      (LinearMap.toMatrix chiralBasis chiralBasis A)ᴴ := by
  simp [chiralAdjoint]

/-- The chiral adjoint is involutive. -/
@[simp]
theorem _root_.Module.End.chiralAdjoint_chiralAdjoint (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralAdjoint A) = A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp

@[simp]
theorem chiralAdjoint_one : chiralAdjoint (1 : Module.End ℂ Dirac) = 1 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp [LinearMap.toMatrix_one]

@[simp]
theorem chiralAdjoint_smul (c : ℂ) (A : Module.End ℂ Dirac) :
    chiralAdjoint (c • A) = (star c) • chiralAdjoint A :=
  map_smulₛₗ chiralAdjoint c A

@[simp]
theorem _root_.Module.End.chiralAdjoint_mul (A B : Module.End ℂ Dirac) :
    chiralAdjoint (A * B) = chiralAdjoint B * chiralAdjoint A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp [LinearMap.toMatrix_mul]

end EpsilonEridani
