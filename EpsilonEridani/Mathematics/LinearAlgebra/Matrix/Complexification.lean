/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import TauCeti.LinearAlgebra.Complex.Complexification
import EpsilonEridani.Mathematics.LinearAlgebra.Complex.Complexification
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Bilinear
import TauCeti.LinearAlgebra.Pi

/-!
# Complexification of matrix families

The complexification of a real matrix family is equivalent to a complex matrix family by pairing
the real and imaginary entries. This identifies the scalar extension of a real-linear map between
such families with a complex-linear map on complex matrix families.
-/

public section

noncomputable section

open Complex TauCeti

namespace EpsilonEridani

variable {ι κ m n p q : Type*}

/-- Pair the real and imaginary entries of a complexified matrix family, using function
coordinates indexed by labels, rows and columns. -/
def complexificationMatrixFamilyEquiv :
    Complexification (ι → Matrix m n ℝ) ≃ₗ[ℂ] (ι → Matrix m n ℂ) :=
  (tensorEquivComplexification _).symm.trans <|
    (LinearEquiv.baseChange ℝ ℂ _ _
      (piMatrixLinearEquiv ℝ (fun _ : ι => m) (fun _ => n) ℝ)).trans <|
      (tensorEquivComplexification _).trans <|
        complexificationPiEquiv.trans (piMatrixLinearEquiv ℂ (fun _ : ι => m) (fun _ => n) ℂ).symm

/-- The coordinate equivalence pairs the entries at each label, row and column. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_apply {z : Complexification (ι → Matrix m n ℝ)}
    (i : ι) (a : m) (b : n) :
    complexificationMatrixFamilyEquiv z i a b = ⟨z.re i a b, z.im i a b⟩ := by
  have h := LinearMap.tensorEquivComplexification_baseChange
    (piMatrixLinearEquiv ℝ (fun _ : ι => m) (fun _ => n) ℝ).toLinearMap
    ((tensorEquivComplexification _).symm z)
  rw [← LinearEquiv.coe_baseChange] at h
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
  simp only [complexificationMatrixFamilyEquiv, LinearEquiv.trans_apply,
    piMatrixLinearEquiv_symm_apply, h,
    complexificationPiEquiv_apply, LinearMap.complexify_apply_re, LinearMap.complexify_apply_im,
    LinearEquiv.coe_toLinearMap, piMatrixLinearEquiv_apply]

/-- The inverse coordinate equivalence takes the real part entrywise. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_symm_re (X : ι → Matrix m n ℂ) :
    (complexificationMatrixFamilyEquiv.symm X).re = fun i => (X i).map re := by
  ext i a b
  have h := congrArg Complex.re
    (complexificationMatrixFamilyEquiv_apply (z := complexificationMatrixFamilyEquiv.symm X) i a b)
  simpa only [LinearEquiv.apply_symm_apply, Matrix.map_apply] using h.symm

/-- The inverse coordinate equivalence takes the imaginary part entrywise. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_symm_im (X : ι → Matrix m n ℂ) :
    (complexificationMatrixFamilyEquiv.symm X).im = fun i => (X i).map im := by
  ext i a b
  have h := congrArg Complex.im
    (complexificationMatrixFamilyEquiv_apply (z := complexificationMatrixFamilyEquiv.symm X) i a b)
  simpa only [LinearEquiv.apply_symm_apply, Matrix.map_apply] using h.symm

/-- Under the coordinate equivalence, the real embedding is entrywise coercion to ℂ. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_ofReal {X : ι → Matrix m n ℝ} :
    complexificationMatrixFamilyEquiv (Complexification.ofReal X) =
      fun i => (X i).map ofRealHom := by
  ext i a b
  apply Complex.ext <;>
    simp only [complexificationMatrixFamilyEquiv_apply, Complexification.ofReal_re,
      Complexification.ofReal_im, Pi.zero_apply, Matrix.zero_apply, Matrix.map_apply,
      ofRealHom_eq_coe, ofReal_re, ofReal_im]

/-- Embed a real matrix family into a complex matrix family entrywise. -/
def ofRealMatrixFamily : (ι → Matrix m n ℝ) →ₗ[ℝ] (ι → Matrix m n ℂ) :=
  ofRealAm.toLinearMap.mapMatrix.compLeft ι

/-- The embedding maps each matrix by the real-to-complex ring homomorphism. -/
theorem ofRealMatrixFamily_apply (X : ι → Matrix m n ℝ) :
    ofRealMatrixFamily X = fun i => (X i).map ofRealHom := by
  rfl

/-- The entrywise embedding exhibits complex matrix families as the base change of real ones,
with no finiteness assumption on the labels or matrix indices. -/
theorem isBaseChange_ofRealMatrixFamily :
    IsBaseChange ℂ (ofRealMatrixFamily (ι := ι) (m := m) (n := n)) :=
  IsBaseChange.of_equiv ((tensorEquivComplexification _).trans complexificationMatrixFamilyEquiv)
    fun X => by
      simp only [LinearEquiv.trans_apply, tensorEquivComplexification_tmul, one_smul,
        complexificationMatrixFamilyEquiv_ofReal, ofRealMatrixFamily_apply]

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
      simp only [L, compLeft_mulRightLinearMap_comp_mulLeftLinearMap_apply,
        ofRealMatrixFamily_apply, Matrix.map_mul]
    simp only [LinearMap.comp_apply, hL, Zℂ, IsBaseChange.linearMapLeftRightHom_comp_apply]
    simp only [ofRealMatrixFamily_apply, P, LinearMap.proj_apply, M, LinearMap.comp_apply,
      mulRightLinearMap_apply, mulLeftLinearMap_apply, ← Matrix.map_mul, h]
  simpa only [P, L, M, LinearMap.comp_apply, LinearMap.proj_apply,
    compLeft_mulRightLinearMap_comp_mulLeftLinearMap_apply, mulRightLinearMap_apply,
    mulLeftLinearMap_apply] using LinearMap.congr_fun hcomp Y

end EpsilonEridani
