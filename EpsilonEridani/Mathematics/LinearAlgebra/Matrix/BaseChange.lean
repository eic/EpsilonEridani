/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Base change of matrix families

For a finite free algebra, applying the algebra map entrywise exhibits matrix families over the
algebra as the scalar extension of matrix families over the base semiring.
`linearMapLeftRightHom_apply_mul_mul_of_intertwines` transfers intertwining of two-sided matrix
actions at a selected output label over the base semiring to the extended actions over the algebra.
This lets equivariance results over `ℂ` be applied to real matrix families.
-/

public section

noncomputable section

open TauCeti TensorProduct

namespace EpsilonEridani

variable {ι κ m n p q R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Apply the algebra map to the entries of a matrix family. -/
def algebraMapMatrixFamily : (ι → Matrix m n R) →ₗ[R] (ι → Matrix m n S) :=
  (Algebra.linearMap R S).mapMatrix.compLeft ι

/-- At each label, applying the algebra map to a matrix family maps that label's matrix. -/
@[simp]
theorem algebraMapMatrixFamily_apply_apply (X : ι → Matrix m n R) (i : ι) :
    algebraMapMatrixFamily X i = (X i).map (algebraMap R S) := by
  ext a b
  simp only [algebraMapMatrixFamily, LinearMap.compLeft_apply, Function.comp_apply,
    LinearMap.mapMatrix_apply, Matrix.map_apply, Algebra.linearMap_apply]

/-- For a finite free algebra, the entrywise algebra map exhibits matrix families as a base
change with arbitrary label and matrix index types. -/
theorem isBaseChange_algebraMapMatrixFamily [Module.Free R S] [Module.Finite R S] :
    IsBaseChange S (algebraMapMatrixFamily (ι := ι) (m := m) (n := n) (R := R) (S := S)) := by
  let eR := piMatrixLinearEquiv R (fun _ : ι => m) (fun _ => n) R
  let eS := piMatrixLinearEquiv S (fun _ : ι => m) (fun _ => n) S
  let e := LinearEquiv.ofBijective (piScalarRightHom R S S (Σ _ : ι, m × n))
    (piScalarRightHom_bijective R S S (Σ _ : ι, m × n))
  refine IsBaseChange.of_equiv
    ((LinearEquiv.baseChange R S _ _ eR).trans (e.trans eS.symm)) fun X => ?_
  ext i a b
  simp only [eR, eS, e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, piScalarRightHom_tmul, piMatrixLinearEquiv_symm_apply,
    piMatrixLinearEquiv_apply, algebraMapMatrixFamily_apply_apply, Matrix.map_apply,
    Algebra.smul_def, mul_one]

/-- If a selected component intertwines two pointwise matrix actions, its scalar extension to
a finite free algebra intertwines the entrywise scalar extensions of those actions. -/
theorem linearMapLeftRightHom_apply_mul_mul_of_intertwines
    [Module.Free R S] [Module.Finite R S]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {Z : (ι → Matrix m n R) →ₗ[R] (κ → Matrix p q R)}
    {A : Matrix m m R} {B : Matrix n n R} {C : Matrix p p R} {D : Matrix q q R}
    (j : κ) (h : ∀ X, Z (fun i => A * X i * B) j = C * Z X j * D)
    (Y : ι → Matrix m n S) :
    (isBaseChange_algebraMapMatrixFamily (S := S)).linearMapLeftRightHom
        (algebraMapMatrixFamily (S := S)) Z
        (fun i => A.map (algebraMap R S) * Y i * B.map (algebraMap R S)) j =
      C.map (algebraMap R S) *
        (isBaseChange_algebraMapMatrixFamily (S := S)).linearMapLeftRightHom
          (algebraMapMatrixFamily (S := S)) Z Y j *
        D.map (algebraMap R S) := by
  let ZS := (isBaseChange_algebraMapMatrixFamily (S := S)).linearMapLeftRightHom
    (algebraMapMatrixFamily (S := S)) Z
  let L := ((mulRightLinearMap m S (B.map (algebraMap R S))).comp
    (mulLeftLinearMap n S (A.map (algebraMap R S)))).compLeft ι
  let M := (mulRightLinearMap p S (D.map (algebraMap R S))).comp
    (mulLeftLinearMap q S (C.map (algebraMap R S)))
  let P := LinearMap.proj (R := S) (φ := fun _ : κ => Matrix p q S) j
  have hL (W : ι → Matrix m n S) :
      L W = fun i => A.map (algebraMap R S) * W i * B.map (algebraMap R S) := by
    funext i
    simp only [L, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.comp_apply,
      mulLeftLinearMap_apply, mulRightLinearMap_apply]
  have hcomp : P.comp (ZS.comp L) = M.comp (P.comp ZS) := by
    apply (isBaseChange_algebraMapMatrixFamily (R := R)).algHom_ext
    intro X
    have hLMap :
        L (algebraMapMatrixFamily X) = algebraMapMatrixFamily (fun i => A * X i * B) := by
      funext i
      simp only [hL, algebraMapMatrixFamily_apply_apply, Matrix.map_mul]
    simp only [LinearMap.comp_apply, hLMap, ZS, IsBaseChange.linearMapLeftRightHom_comp_apply]
    simp only [P, LinearMap.proj_apply, algebraMapMatrixFamily_apply_apply, M,
      LinearMap.comp_apply, mulRightLinearMap_apply, mulLeftLinearMap_apply, ← Matrix.map_mul, h]
  simpa only [P, ZS, hL, M, LinearMap.comp_apply, LinearMap.proj_apply,
    mulRightLinearMap_apply, mulLeftLinearMap_apply] using
    LinearMap.congr_fun hcomp Y

end EpsilonEridani
