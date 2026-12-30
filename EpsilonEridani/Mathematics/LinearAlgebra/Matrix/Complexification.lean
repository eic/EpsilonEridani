/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Complexification of matrix families

The entrywise real embedding exhibits complex matrix families as the scalar extension of real
matrix families. The base-change proof uses Tau Ceti's `piMatrixLinearEquiv` and
`TensorProduct.piScalarRightHom_bijective`.
-/

public section

noncomputable section

open Complex TauCeti TensorProduct

namespace EpsilonEridani

variable {ι κ m n p q : Type*}

/-- Embed a real matrix family into a complex matrix family entrywise. -/
def ofRealMatrixFamily : (ι → Matrix m n ℝ) →ₗ[ℝ] (ι → Matrix m n ℂ) :=
  ofRealAm.toLinearMap.mapMatrix.compLeft ι

/-- At each label the embedding maps the matrix by the real-to-complex ring homomorphism. -/
@[simp]
theorem ofRealMatrixFamily_apply_apply (X : ι → Matrix m n ℝ) (i : ι) :
    ofRealMatrixFamily X i = (X i).map ofRealHom := by
  ext a b
  change (X i).map ofRealAm a b = (X i).map ofRealHom a b
  simp only [Matrix.map_apply, ofRealAm_coe, ofRealHom_eq_coe]

/-- The embedding maps each matrix by the real-to-complex ring homomorphism. -/
theorem ofRealMatrixFamily_apply (X : ι → Matrix m n ℝ) :
    ofRealMatrixFamily X = fun i => (X i).map ofRealHom :=
  funext (ofRealMatrixFamily_apply_apply X)

/-- The entrywise embedding exhibits complex matrix families as the base change of real ones,
with no finiteness assumption on the labels or matrix indices. -/
theorem isBaseChange_ofRealMatrixFamily :
    IsBaseChange ℂ (ofRealMatrixFamily (ι := ι) (m := m) (n := n)) := by
  let eℝ := piMatrixLinearEquiv ℝ (fun _ : ι => m) (fun _ => n) ℝ
  let eℂ := piMatrixLinearEquiv ℂ (fun _ : ι => m) (fun _ => n) ℂ
  let e := LinearEquiv.ofBijective (piScalarRightHom ℝ ℂ ℂ (Σ _ : ι, m × n))
    (piScalarRightHom_bijective ℝ ℂ ℂ (Σ _ : ι, m × n))
  refine IsBaseChange.of_equiv
    ((LinearEquiv.baseChange ℝ ℂ _ _ eℝ).trans (e.trans eℂ.symm)) fun X => ?_
  ext i a b
  simp only [eℝ, eℂ, e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, piScalarRightHom_tmul, piMatrixLinearEquiv_symm_apply,
    piMatrixLinearEquiv_apply, ofRealMatrixFamily_apply_apply, Matrix.map_apply,
    ofRealHom_eq_coe, real_smul, mul_one]

/-- If a selected component intertwines two pointwise matrix actions over ℝ, its scalar
extension intertwines the entrywise complexifications of those actions. -/
theorem linearMapLeftRightHom_apply_mul_mul_of_intertwines
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {C : Matrix p p ℝ} {D : Matrix q q ℝ}
    (j : κ) (h : ∀ X, Z (fun i => A * X i * B) j = C * Z X j * D)
    (Y : ι → Matrix m n ℂ) :
    isBaseChange_ofRealMatrixFamily.linearMapLeftRightHom ofRealMatrixFamily Z
        (fun i => A.map ofRealHom * Y i * B.map ofRealHom) j =
      C.map ofRealHom *
        isBaseChange_ofRealMatrixFamily.linearMapLeftRightHom ofRealMatrixFamily Z Y j *
        D.map ofRealHom := by
  let Zℂ := isBaseChange_ofRealMatrixFamily.linearMapLeftRightHom ofRealMatrixFamily Z
  let L := ((mulRightLinearMap m ℂ (B.map ofRealHom)).comp
    (mulLeftLinearMap n ℂ (A.map ofRealHom))).compLeft ι
  let M := (mulRightLinearMap p ℂ (D.map ofRealHom)).comp
    (mulLeftLinearMap q ℂ (C.map ofRealHom))
  let P := LinearMap.proj (R := ℂ) (φ := fun _ : κ => Matrix p q ℂ) j
  have hcomp : P.comp (Zℂ.comp L) = M.comp (P.comp Zℂ) := by
    apply isBaseChange_ofRealMatrixFamily.algHom_ext
    intro X
    have hL : L (ofRealMatrixFamily X) = ofRealMatrixFamily (fun i => A * X i * B) := by
      change (fun i => A.map ofRealHom * ofRealMatrixFamily X i * B.map ofRealHom) = _
      funext i
      simp only [ofRealMatrixFamily_apply_apply, Matrix.map_mul]
    simp only [LinearMap.comp_apply, hL, Zℂ, IsBaseChange.linearMapLeftRightHom_comp_apply]
    simp only [ofRealMatrixFamily_apply, P, LinearMap.proj_apply, M, LinearMap.comp_apply,
      mulRightLinearMap_apply, mulLeftLinearMap_apply, ← Matrix.map_mul, h]
  exact LinearMap.congr_fun hcomp Y

end EpsilonEridani
