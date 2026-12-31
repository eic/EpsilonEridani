/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.RingTheory.GradedAlgebra.TwistByDegree
import EpsilonEridani.Mathematics.Algebra.DirectSum.DecompositionExtensions

/-!
# Composition of twists by the degree

Tau Ceti's `AlgHom.twistByDegree` multiplies the value in degree `n` of an algebra map `φ : B → A`
from an `ℕ`-graded algebra by `a ^ n`, for an element `a` of the commutative algebra `A`. Successive
twists multiply.

## Main statements

* `AlgHom.twistByDegree_twistByDegree`: twisting by `a` and then by `b` is twisting by `a * b`.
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

end AlgHom
