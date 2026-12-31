/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Rescale
public import TauCeti.RingTheory.GradedAlgebra.TwistByDegree
import EpsilonEridani.Mathematics.Algebra.DirectSum.DecompositionExtensions

/-!
# Composition of twists by the degree, and rescalings as twists

Tau Ceti's `AlgHom.twistByDegree` multiplies the value in degree `n` of an algebra map `φ : B → A`
from an `ℕ`-graded algebra by `a ^ n`, for an element `a` of the commutative algebra `A`. Successive
twists multiply. Tau Ceti's `TauCeti.GradedAlgebra.rescale` multiplies the elements of degree `n` of
`B` by `χ n = χ 1 ^ n`, for an additive character `χ` of `ℕ`, so that composition with it is the
twist by `χ 1`.

## Main statements

* `AlgHom.twistByDegree_twistByDegree`: twisting by `a` and then by `b` is twisting by `a * b`.
* `AlgHom.comp_rescale`: composing with the rescaling by `χ` is twisting by `χ 1`.
-/

public section

namespace AlgHom

variable {R B A : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [CommSemiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]

/-- Twisting by `a` and then by `b` is twisting by `a * b`. -/
@[simp]
theorem twistByDegree_twistByDegree (φ : B →ₐ[R] A) (a b : A) :
    (φ.twistByDegree 𝒜 a).twistByDegree 𝒜 b = φ.twistByDegree 𝒜 (a * b) :=
  DirectSum.decompose_algHom_ext 𝒜 fun n x hx => by
    simp only [twistByDegree_of_mem _ _ hx, mul_pow, mul_assoc]

/-- Composing an algebra map from an `ℕ`-graded algebra with the rescaling by an additive character
`χ` is twisting it by `χ 1`. -/
theorem comp_rescale (φ : B →ₐ[R] A) (χ : AddChar ℕ R) :
    φ.comp (TauCeti.GradedAlgebra.rescale 𝒜 χ).toAlgHom =
      φ.twistByDegree 𝒜 (algebraMap R A (χ 1)) :=
  DirectSum.decompose_algHom_ext 𝒜 fun n x hx => by
    simp [TauCeti.GradedAlgebra.rescale_of_mem 𝒜 χ hx, φ.twistByDegree_of_mem _ hx,
      Algebra.smul_def, mul_comm, ← map_pow, ← AddChar.map_nsmul_eq_pow]

end AlgHom
