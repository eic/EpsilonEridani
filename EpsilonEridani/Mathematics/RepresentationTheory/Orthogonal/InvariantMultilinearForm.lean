/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.InvariantTensor
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthogonal invariants from multilinear forms

The standard orthonormal-basis components of an invariant real multilinear form on
Euclidean space define a tensor fixed by the orthogonal group.
-/

public section

namespace EpsilonEridani

open TauCeti
open scoped Matrix TensorProduct

/-- The basis components of an invariant real multilinear form give an invariant boundary tensor. -/
theorem boundaryTensor_mem_invariants_of_forall_comp_linearIsometryEquiv_eq {n k : ℕ}
    {T : (Fin k ⊕ Fin k → EuclideanSpace ℝ (Fin n)) →ₘₗ[ℝ] ℝ}
    (hT : ∀ (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) v,
      T (R ∘ v) = T v) :
    (boundaryTensorBasis ℝ n k).equivFun.symm
        (fun w => T (EuclideanSpace.basisFun (Fin n) ℝ ∘ w)) ∈
      (Representation.piTensorProduct fun _ : Fin k ⊕ Fin k =>
        stdOrthogonalRep ℝ n).invariants := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B := boundaryTensorBasis ℝ n k
  rw [Representation.mem_invariants]
  intro g
  let A : Matrix (Fin n) (Fin n) ℝ := g
  -- The transpose acts on the arguments because the tensor components are evaluations of a form.
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv (Matrix.UnitaryGroup.transpose g)
  have hR (j : Fin n) : R (b j) = ∑ i, A j i • b i := by
    apply WithLp.ofLp_injective 2
    calc
      (R (b j)).ofLp = A.row j := by
        simp only [R, b, A, EuclideanSpace.basisFun_apply,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_single, WithLp.ofLp_toLp,
          Matrix.UnitaryGroup.transpose_coe, Matrix.col_transpose]
      _ = (∑ i, A j i • b i).ofLp := by
        rw [WithLp.ofLp_sum]
        funext l
        simp [b, Matrix.row, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  apply B.ext_elem
  intro w
  have hcoord (m) : B.repr (B.equivFun.symm (fun w => T (b ∘ w))) m = T (b ∘ m) :=
    congrFun (B.equivFun.apply_symm_apply _) m
  rw [hcoord, Representation.piTensorProduct_apply]
  simp_rw [stdOrthogonalRep_apply, Module.Basis.equivFun_symm_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hexpand : T (b ∘ w) = ∑ m : Fin k ⊕ Fin k → Fin n,
      (∏ s, A (w s) (m s)) * T (b ∘ m) := by
    calc
      T (b ∘ w) = T (R ∘ b ∘ w) := (hT R (b ∘ w)).symm
      _ = T (fun s => ∑ i, A (w s) i • b i) := congrArg T (funext fun s => hR (w s))
      _ = _ := by
        rw [T.map_sum]
        simp only [T.map_smul_univ, RingHom.id_apply, smul_eq_mul, Function.comp_def]
  rw [hexpand]
  apply Finset.sum_congr rfl
  intro m _
  rw [boundaryTensorBasis_apply, PiTensorProduct.map_tprod, repr_boundaryTensorBasis_tprod,
    mul_comm]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, A, b]

end EpsilonEridani
