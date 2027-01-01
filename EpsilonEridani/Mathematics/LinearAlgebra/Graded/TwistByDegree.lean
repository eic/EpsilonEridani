/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Module.LinearMap.Basic
public import TauCeti.LinearAlgebra.End.DiagonalAction
import EpsilonEridani.Mathematics.LinearAlgebra.End.DiagonalActionExtensions
import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# Twisting a linear map by the degree

Let `C` be a module graded by `𝒞 : ℕ → Submodule R C`, `f : C → M` a linear map and `a` an element
of a monoid acting on `M`. The twist of `f` by `a` multiplies the value of `f` in degree `n` by
`a ^ n`. This is the analogue for linear maps of Tau Ceti's `AlgHom.twistByDegree`.

## Main definitions

* `LinearMap.twistByDegree`: the twist of a linear map by the degree.

## Main statements

* `LinearMap.twistByDegree_of_mem`: the values on homogeneous elements.
* `LinearMap.twistByDegree_twistByDegree`: twisting by `a` and then by `b` is twisting by `a * b`.
* `LinearMap.comp_twistByDegree`: the twist is natural in the target.
* `LinearMap.comp_diagonalAlgHom`: composing with the rescaling of `C` by an additive character `χ`
  of `ℕ` is twisting by `χ 1`.
-/

public section

open DirectSum

namespace LinearMap

variable {R S C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [AddCommMonoid M]
  [Module R M]

section Monoid

variable [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]

/-- The twist of a linear map by the degree: for `f : C →ₗ[R] M` on a module graded by
`𝒞 : ℕ → Submodule R C`, the linear map with value `a ^ n • f x` at an element `x` of degree `n`. -/
noncomputable def twistByDegree (f : C →ₗ[R] M) (𝒞 : ℕ → Submodule R C) [Decomposition 𝒞] (a : S) :
    C →ₗ[R] M :=
  homogeneousExtend 𝒞 fun n => a ^ n • f ∘ₗ (𝒞 n).subtype

variable (f : C →ₗ[R] M) {𝒞 : ℕ → Submodule R C} [Decomposition 𝒞] (a : S)

/-- On an element of degree `n` the twist by `a` is multiplication by `a ^ n`. -/
theorem twistByDegree_of_mem {n : ℕ} {x : C} (hx : x ∈ 𝒞 n) :
    f.twistByDegree 𝒞 a x = a ^ n • f x := by
  simp [twistByDegree, homogeneousExtend_of_mem 𝒞 _ hx]

/-- Subtype-coercion form of `twistByDegree_of_mem`. -/
@[simp]
theorem twistByDegree_coe {n : ℕ} (x : 𝒞 n) : f.twistByDegree 𝒞 a (x : C) = a ^ n • f x :=
  f.twistByDegree_of_mem a x.property

variable (𝒞) in
/-- The twist by `1` is the original map. -/
@[simp]
theorem twistByDegree_one : f.twistByDegree 𝒞 (1 : S) = f :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp

variable (𝒞) in
/-- The twist of the zero map is zero. -/
@[simp]
theorem zero_twistByDegree : (0 : C →ₗ[R] M).twistByDegree 𝒞 a = 0 :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp

/-- The twist is additive in the linear map. -/
@[simp]
theorem add_twistByDegree (g : C →ₗ[R] M) :
    (f + g).twistByDegree 𝒞 a = f.twistByDegree 𝒞 a + g.twistByDegree 𝒞 a :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp

/-- The twist is homogeneous in the linear map. -/
@[simp]
theorem smul_twistByDegree (r : R) :
    (r • f).twistByDegree 𝒞 a = r • f.twistByDegree 𝒞 a :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp [smul_comm r]

/-- The twist is natural in the target, for linear maps that commute with the action of the
scale. -/
theorem comp_twistByDegree {N : Type*} [AddCommMonoid N] [Module R N] [DistribMulAction S N]
    [SMulCommClass R S N] (g : M →ₗ[R] N) (hg : ∀ x, g (a • x) = a • g x) :
    g ∘ₗ f.twistByDegree 𝒞 a = (g ∘ₗ f).twistByDegree 𝒞 a := by
  have hpow (n : ℕ) (x : M) : g (a ^ n • x) = a ^ n • g x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, mul_smul, ih, hg]
  exact decompose_lhom_ext 𝒞 fun n => by ext; simp [hpow]

end Monoid

section Semiring

variable [Semiring S] [Module S M] [SMulCommClass R S M] (f : C →ₗ[R] M) {𝒞 : ℕ → Submodule R C}
  [Decomposition 𝒞]

/-- The twist by `0` applies the original map to the component of degree `0`. -/
@[simp]
theorem twistByDegree_zero_apply (x : C) :
    f.twistByDegree 𝒞 (0 : S) x = f (decompose 𝒞 x 0) := by
  induction x using Decomposition.inductionOn 𝒞 with
  | zero => simp
  | @homogeneous n x =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [decompose_of_mem_ne 𝒞 x.property hn, twistByDegree_coe, zero_pow hn, zero_smul, map_zero]
  | add x y hx hy => simp [hx, hy]

/-- The twist by the image of a scalar `r` of the base ring is the twist by `r`. -/
@[simp]
theorem twistByDegree_algebraMap [Algebra R S] [IsScalarTower R S M] (r : R) :
    f.twistByDegree 𝒞 (algebraMap R S r) = f.twistByDegree 𝒞 r :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp [← map_pow]

/-- Composing a linear map from an `ℕ`-graded module with the rescaling by an additive character `χ`
is twisting it by `χ 1`. -/
theorem comp_diagonalAlgHom (χ : AddChar ℕ R) :
    f ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom χ = f.twistByDegree 𝒞 (χ 1) :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp [← AddChar.map_nsmul_eq_pow]

end Semiring

/-- Twisting by `a` and then by `b` is twisting by `a * b`. -/
@[simp]
theorem twistByDegree_twistByDegree [CommMonoid S] [DistribMulAction S M] [SMulCommClass R S M]
    (f : C →ₗ[R] M) {𝒞 : ℕ → Submodule R C} [Decomposition 𝒞] (a b : S) :
    (f.twistByDegree 𝒞 a).twistByDegree 𝒞 b = f.twistByDegree 𝒞 (a * b) :=
  decompose_lhom_ext 𝒞 fun n => by ext; simp [smul_smul, mul_pow, mul_comm]

end LinearMap
