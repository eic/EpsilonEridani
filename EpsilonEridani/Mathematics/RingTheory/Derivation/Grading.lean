/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# The derivation of a graded algebra given by the degree

Let `A` be a commutative `R`-algebra graded by `𝒜 : ι → Submodule R A`, and `w : ι →+ R` an additive
map. Since degrees add under multiplication, the linear map that multiplies an element of degree `i`
by `w i` is a derivation of `A`. For a grading by `ℕ` and `w` the cast `ℕ → R` it is the Euler
operator, which multiplies an element of degree `n` by `n`.

This is the analogue for commutative algebras of Mathlib's `LieDerivation.ofGrading`.

## Main definitions

* `Derivation.ofGrading`: the derivation acting on `𝒜 i` as multiplication by `w i`.

## Main statements

* `Derivation.ofGrading_of_mem`: its value on homogeneous elements.
* `Derivation.decompose_ofGrading`: its effect on homogeneous components.
* `Derivation.iterate_ofGrading_of_mem`: its iterates on homogeneous elements.
-/

public section

open DirectSum

namespace Derivation

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [DecidableEq ι]
  [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (w : ι →+ R)

/-- The derivation of a graded commutative algebra that multiplies the elements of degree `i` by
`w i`, for an additive map `w` from the degrees to the scalars. -/
noncomputable def ofGrading : Derivation R A A where
  toLinearMap := homogeneousExtend 𝒜 fun i => w i • (𝒜 i).subtype
  map_one_eq_zero' := by
    simp [homogeneousExtend_of_mem 𝒜 _ (SetLike.GradedOne.one_mem (A := 𝒜))]
  leibniz' a b := by
    induction a using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
    | homogeneous a =>
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
      | homogeneous b =>
        simp [homogeneousExtend_of_mem 𝒜 _ (SetLike.GradedMul.mul_mem a.property b.property),
          add_smul, mul_comm, add_comm]

variable {𝒜} in
/-- On an element of degree `i`, the derivation `ofGrading 𝒜 w` is multiplication by `w i`. -/
theorem ofGrading_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) : ofGrading 𝒜 w a = w i • a :=
  homogeneousExtend_of_mem 𝒜 _ ha

/-- Subtype-coercion form of `ofGrading_of_mem`. -/
@[simp]
theorem ofGrading_coe {i : ι} (a : 𝒜 i) : ofGrading 𝒜 w (a : A) = w i • (a : A) :=
  ofGrading_of_mem w a.property

/-- The derivation `ofGrading 𝒜 w` multiplies the component of degree `i` by `w i`. -/
@[simp]
theorem decompose_ofGrading (a : A) (i : ι) :
    decompose 𝒜 (ofGrading 𝒜 w a) i = w i • decompose 𝒜 a i := by
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | @homogeneous j a =>
    rw [ofGrading_coe, decompose_smul, decompose_coe, DirectSum.smul_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [of_eq_of_ne _ _ _ hij]

/-- The derivation `ofGrading 𝒜 w` preserves the degree. -/
theorem isHomogeneous_ofGrading :
    LinearMap.IsHomogeneous (ofGrading 𝒜 w).toLinearMap 𝒜 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun i a ha => by
    simpa [ofGrading_of_mem w ha] using (𝒜 i).smul_mem (w i) ha

variable {𝒜} in
/-- On an element of degree `i`, the `k`-th iterate of `ofGrading 𝒜 w` is multiplication by
`w i ^ k`. -/
theorem iterate_ofGrading_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) (k : ℕ) :
    (ofGrading 𝒜 w)^[k] a = w i ^ k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, ofGrading_of_mem w ha, smul_smul,
      pow_succ]

end Derivation
