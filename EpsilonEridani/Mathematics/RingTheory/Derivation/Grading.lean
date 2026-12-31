/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.DirectSum.DegreeSMul
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# The derivation of a graded algebra given by the degree

Let `A` be an `R`-algebra graded by `𝒜 : ι → Submodule R A`, and `w : ι →+ R` an additive map. Since
degrees add under multiplication, the linear map `DirectSum.degreeSMul 𝒜 w` that multiplies an
element of degree `i` by `w i` satisfies the Leibniz rule. Mathlib's `Derivation` is restricted to
commutative algebras, so the derivation is given in two forms: as a Tau Ceti `BimoduleDerivation`
for an arbitrary algebra, and as a `Derivation` for a commutative one.

This is the analogue for associative algebras of Mathlib's `LieDerivation.ofGrading`.

## Main definitions

* `TauCeti.BimoduleDerivation.ofGrading`: the derivation of a graded algebra acting on `𝒜 i` as
  multiplication by `w i`.
* `Derivation.ofGrading`: the same map as a `Derivation` of a graded commutative algebra.
-/

public section

open DirectSum

namespace TauCeti.BimoduleDerivation

variable {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [DecidableEq ι]
  [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (w : ι →+ R)

/-- The derivation of a graded algebra that multiplies the elements of degree `i` by `w i`, for an
additive map `w` from the degrees to the scalars. -/
noncomputable def ofGrading : BimoduleDerivation R A A where
  toLinearMap := degreeSMul 𝒜 w
  map_one_eq_zero' := by
    simp [degreeSMul_of_mem w (SetLike.GradedOne.one_mem (A := 𝒜))]
  leibniz' a b := by
    induction a using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
    | homogeneous a =>
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add b b' hb hb' =>
        simp only [mul_add, map_add, hb, hb', MulOpposite.op_add, add_smul, smul_add]; abel
      | homogeneous b =>
        simp [degreeSMul_of_mem w (SetLike.GradedMul.mul_mem a.property b.property), add_smul,
          add_comm]

/-- The derivation `ofGrading 𝒜 w` is the endomorphism `degreeSMul 𝒜 w`. -/
@[simp]
theorem ofGrading_apply (a : A) : ofGrading 𝒜 w a = degreeSMul 𝒜 w a :=
  (rfl)

end TauCeti.BimoduleDerivation

namespace Derivation

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [DecidableEq ι]
  [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (w : ι →+ R)

/-- The derivation of a graded commutative algebra that multiplies the elements of degree `i` by
`w i`, for an additive map `w` from the degrees to the scalars. -/
noncomputable def ofGrading : Derivation R A A where
  toLinearMap := degreeSMul 𝒜 w
  map_one_eq_zero' := (TauCeti.BimoduleDerivation.ofGrading 𝒜 w).map_one_eq_zero
  leibniz' a b :=
    ((TauCeti.BimoduleDerivation.ofGrading 𝒜 w).leibniz a b).trans (by simp [mul_comm b])

/-- The derivation `ofGrading 𝒜 w` is the endomorphism `degreeSMul 𝒜 w`. -/
@[simp]
theorem ofGrading_apply (a : A) : ofGrading 𝒜 w a = degreeSMul 𝒜 w a :=
  (rfl)

end Derivation
