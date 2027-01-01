/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Graded.TwistByDegree
public import TauCeti.RingTheory.GradedAlgebra.Rescale
public import TauCeti.RingTheory.GradedAlgebra.TwistByDegree
import EpsilonEridani.Mathematics.RingTheory.GradedAlgebra.RescaleExtensions

/-!
# Composition of twists by the degree, and rescalings as twists

Tau Ceti's `AlgHom.twistByDegree` multiplies the value in degree `n` of an algebra map `φ : B → A`
from an `ℕ`-graded algebra by `a ^ n`, for an element `a` of the commutative algebra `A`. Successive
twists multiply. Tau Ceti's `TauCeti.GradedAlgebra.rescale` multiplies the elements of degree `n` of
`B` by `χ n = χ 1 ^ n`, for an additive character `χ` of `ℕ` with values in the base ring, so that
composition with it is the twist by the image of `χ 1` under the structure map of `A`.

## Main statements

* `AlgHom.twistByDegree_twistByDegree`: twisting by `a` and then by `b` is twisting by `a * b`.
* `AlgHom.toLinearMap_twistByDegree`: the underlying linear map is twisted by
  `LinearMap.twistByDegree`.
* `LinearMap.comp_rescale`: composing a linear map with the rescaling by `χ` is twisting by `χ 1`.
* `AlgHom.comp_rescale`: composing with the rescaling by `χ` is twisting by the image of `χ 1` in
  the target algebra.
-/

public section

/-- Composing a linear map from an `ℕ`-graded algebra with the rescaling by an additive character
`χ` is twisting it by `χ 1`. -/
theorem LinearMap.comp_rescale {R B M : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜] (f : B →ₗ[R] M)
    (χ : AddChar ℕ R) :
    f ∘ₗ (TauCeti.GradedAlgebra.rescale 𝒜 χ).toAlgHom.toLinearMap = f.twistByDegree 𝒜 (χ 1) := by
  rw [TauCeti.GradedAlgebra.toLinearMap_rescale, f.comp_diagonalAlgHom]

namespace AlgHom

variable {R B A : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [CommSemiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]

/-- The linear map underlying the twist of an algebra map is the twist of its underlying linear
map. -/
@[simp]
theorem toLinearMap_twistByDegree (φ : B →ₐ[R] A) (a : A) :
    (φ.twistByDegree 𝒜 a).toLinearMap = φ.toLinearMap.twistByDegree 𝒜 a :=
  DirectSum.decompose_lhom_ext 𝒜 fun n => by
    ext x
    simp [φ.twistByDegree_of_mem a x.property, mul_comm]

/-- Twisting by `a` and then by `b` is twisting by `a * b`. -/
@[simp]
theorem twistByDegree_twistByDegree (φ : B →ₐ[R] A) (a b : A) :
    (φ.twistByDegree 𝒜 a).twistByDegree 𝒜 b = φ.twistByDegree 𝒜 (a * b) :=
  toLinearMap_injective (by simp)

/-- Composing an algebra map from an `ℕ`-graded algebra with the rescaling by an additive character
`χ` is twisting it by the image of `χ 1` under the structure map of the target algebra. -/
theorem comp_rescale (φ : B →ₐ[R] A) (χ : AddChar ℕ R) :
    φ.comp (TauCeti.GradedAlgebra.rescale 𝒜 χ).toAlgHom =
      φ.twistByDegree 𝒜 (algebraMap R A (χ 1)) :=
  toLinearMap_injective (by simp [LinearMap.comp_rescale])

end AlgHom
