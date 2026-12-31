/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# Multiplication by a weight of the degree

Let `M` be an `R`-module graded by `𝒜 : ι → Submodule R M`, and `w : ι → R` a function of the
degree. This file defines the linear endomorphism of `M` that multiplies an element of degree `i` by
`w i`. For a grading by `ℕ` and `w` the cast `ℕ → R` it is the Euler operator.

## Main definitions

* `DirectSum.degreeSMul`: the endomorphism acting on `𝒜 i` as multiplication by `w i`.

## Main statements

* `DirectSum.degreeSMul_of_mem`: its value on homogeneous elements.
* `DirectSum.decompose_degreeSMul`: its effect on homogeneous components.
* `DirectSum.degreeSMul_pow`: its powers.
-/

public section

namespace DirectSum

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  (𝒜 : ι → Submodule R M) [Decomposition 𝒜] (w : ι → R)

/-- The endomorphism of a graded module that multiplies the elements of degree `i` by `w i`. -/
noncomputable def degreeSMul : Module.End R M :=
  homogeneousExtend 𝒜 fun i => w i • (𝒜 i).subtype

variable {𝒜} in
/-- On an element of degree `i`, `degreeSMul 𝒜 w` is multiplication by `w i`. -/
theorem degreeSMul_of_mem {i : ι} {x : M} (hx : x ∈ 𝒜 i) : degreeSMul 𝒜 w x = w i • x :=
  homogeneousExtend_of_mem 𝒜 _ hx

/-- Subtype-coercion form of `degreeSMul_of_mem`. -/
@[simp]
theorem degreeSMul_coe {i : ι} (x : 𝒜 i) : degreeSMul 𝒜 w (x : M) = w i • (x : M) :=
  degreeSMul_of_mem w x.property

/-- The endomorphism `degreeSMul 𝒜 w` multiplies the component of degree `i` by `w i`. -/
@[simp]
theorem decompose_degreeSMul (x : M) (i : ι) :
    decompose 𝒜 (degreeSMul 𝒜 w x) i = w i • decompose 𝒜 x i := by
  induction x using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous j x =>
    rw [degreeSMul_coe, decompose_smul, decompose_coe, DirectSum.smul_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [of_eq_of_ne _ _ _ hij]

/-- The endomorphism `degreeSMul 𝒜 w` preserves the degree. -/
theorem isHomogeneous_degreeSMul [AddMonoid ι] :
    LinearMap.IsHomogeneous (degreeSMul 𝒜 w) 𝒜 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun i x hx => by
    simpa [degreeSMul_of_mem w hx] using (𝒜 i).smul_mem (w i) hx

/-- The `k`-th power of `degreeSMul 𝒜 w` multiplies the elements of degree `i` by `w i ^ k`. -/
theorem degreeSMul_pow (k : ℕ) : degreeSMul 𝒜 w ^ k = degreeSMul 𝒜 (w ^ k) := by
  refine decompose_lhom_ext 𝒜 fun i => LinearMap.ext fun x => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, degreeSMul_coe] at ih ⊢
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, degreeSMul_coe, smul_smul, Pi.pow_apply,
      Pi.pow_apply, pow_succ]

end DirectSum
