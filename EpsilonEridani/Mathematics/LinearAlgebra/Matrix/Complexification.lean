/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Complex.Complexification
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Coordinates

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
    (LinearEquiv.baseChange ℝ ℂ _ _ (matrixFamilyCoordinates ℝ)).trans <|
      (tensorEquivComplexification _).trans <|
        complexificationPiEquiv.trans (matrixFamilyCoordinates ℂ).symm

/-- The coordinate equivalence pairs the entries at each label, row and column. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_apply {z : Complexification (ι → Matrix m n ℝ)}
    (i : ι) (a : m) (b : n) :
    complexificationMatrixFamilyEquiv z i a b = ⟨z.re i a b, z.im i a b⟩ := by
  have h := LinearMap.tensorEquivComplexification_baseChange
    (matrixFamilyCoordinates ℝ).toLinearMap ((tensorEquivComplexification _).symm z)
  rw [← LinearEquiv.coe_baseChange] at h
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
  simp only [complexificationMatrixFamilyEquiv, LinearEquiv.trans_apply,
    matrixFamilyCoordinates_symm_apply, h,
    complexificationPiEquiv_apply, LinearMap.complexify_apply_re, LinearMap.complexify_apply_im,
    LinearEquiv.coe_toLinearMap, matrixFamilyCoordinates_apply]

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

/-- Scalar extension in matrix coordinates, as a real-linear map between spaces of linear maps. -/
def complexifyMatrixFamilyMap :
    ((ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)) →ₗ[ℝ]
      ((ι → Matrix m n ℂ) →ₗ[ℂ] (κ → Matrix p q ℂ)) :=
  ((complexificationMatrixFamilyEquiv.arrowCongr
    complexificationMatrixFamilyEquiv).restrictScalars ℝ).toLinearMap ∘ₗ
    ((Complexification.linearMapEquiv _ _).restrictScalars ℝ).toLinearMap ∘ₗ
    Complexification.ofRealLm _

/-- Scalar extension in matrix coordinates is the transport of `LinearMap.complexify`. -/
theorem complexifyMatrixFamilyMap_def {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)} :
    complexifyMatrixFamilyMap Z =
      complexificationMatrixFamilyEquiv.arrowCongr complexificationMatrixFamilyEquiv
        Z.complexify := by
  simp only [complexifyMatrixFamilyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, Complexification.ofRealLm_apply,
    Complexification.linearMapEquiv_ofReal]

/-- Scalar extension preserves the identity map of a matrix family. -/
@[simp]
theorem complexifyMatrixFamilyMap_id :
    complexifyMatrixFamilyMap (LinearMap.id : (ι → Matrix m n ℝ) →ₗ[ℝ] (ι → Matrix m n ℝ)) =
      LinearMap.id := by
  rw [complexifyMatrixFamilyMap_def, LinearMap.complexify_id]
  exact LinearMap.ext fun X => by
    simp only [LinearEquiv.arrowCongr_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- Scalar extension preserves composition of linear maps between matrix families. -/
@[simp]
theorem complexifyMatrixFamilyMap_comp {τ u v : Type*}
    {W : (κ → Matrix p q ℝ) →ₗ[ℝ] (τ → Matrix u v ℝ)}
    {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)} :
    complexifyMatrixFamilyMap (W.comp Z) =
      (complexifyMatrixFamilyMap W).comp (complexifyMatrixFamilyMap Z) := by
  rw [complexifyMatrixFamilyMap_def, LinearMap.complexify_comp,
    complexifyMatrixFamilyMap_def, complexifyMatrixFamilyMap_def]
  exact LinearEquiv.arrowCongr_comp _ _ _ _ _

/-- The scalar extension applies the real-linear map separately to the real and imaginary parts. -/
theorem complexifyMatrixFamilyMap_apply {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {X : ι → Matrix m n ℂ} (j : κ) (a : p) (b : q) :
    complexifyMatrixFamilyMap Z X j a b =
      ⟨Z (fun i => (X i).map re) j a b, Z (fun i => (X i).map im) j a b⟩ := by
  simp only [complexifyMatrixFamilyMap_def, LinearEquiv.arrowCongr_apply,
    complexificationMatrixFamilyEquiv_apply, LinearMap.complexify_apply_re,
    LinearMap.complexify_apply_im, complexificationMatrixFamilyEquiv_symm_re,
    complexificationMatrixFamilyEquiv_symm_im]

/-- The real part of an extended map is its original action on the real parts. -/
@[simp]
theorem complexifyMatrixFamilyMap_apply_re {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {X : ι → Matrix m n ℂ} (j : κ) (a : p) (b : q) :
    (complexifyMatrixFamilyMap Z X j a b).re = Z (fun i => (X i).map re) j a b := by
  rw [complexifyMatrixFamilyMap_apply]

/-- The imaginary part of an extended map is its original action on the imaginary parts. -/
@[simp]
theorem complexifyMatrixFamilyMap_apply_im {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {X : ι → Matrix m n ℂ} (j : κ) (a : p) (b : q) :
    (complexifyMatrixFamilyMap Z X j a b).im = Z (fun i => (X i).map im) j a b := by
  rw [complexifyMatrixFamilyMap_apply]

/-- Scalar extension agrees with the original map on real matrix families. -/
@[simp]
theorem complexifyMatrixFamilyMap_ofReal {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {X : ι → Matrix m n ℝ} :
    complexifyMatrixFamilyMap Z (fun i => (X i).map ofRealHom) =
      fun j => (Z X j).map ofRealHom := by
  rw [← complexificationMatrixFamilyEquiv_ofReal]
  simp only [complexifyMatrixFamilyMap_def, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply, LinearMap.complexify_ofReal]
  exact complexificationMatrixFamilyEquiv_ofReal

/-- A complex-linear map is the scalar extension of a given real-linear map exactly
when it agrees with that map on all entrywise real embeddings. -/
theorem eq_complexifyMatrixFamilyMap_iff
    {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {S : (ι → Matrix m n ℂ) →ₗ[ℂ] (κ → Matrix p q ℂ)} :
    S = complexifyMatrixFamilyMap Z ↔
      ∀ X, S (fun i => (X i).map ofRealHom) = fun j => (Z X j).map ofRealHom := by
  let e :
      (Complexification (ι → Matrix m n ℝ) →ₗ[ℂ] Complexification (κ → Matrix p q ℝ)) ≃ₗ[ℂ]
        ((ι → Matrix m n ℂ) →ₗ[ℂ] (κ → Matrix p q ℂ)) :=
    complexificationMatrixFamilyEquiv.arrowCongr complexificationMatrixFamilyEquiv
  rw [complexifyMatrixFamilyMap_def, ← e.symm_apply_eq]
  rw [LinearMap.eq_complexify_iff]
  simp only [e, LinearEquiv.arrowCongr_symm_apply, LinearEquiv.symm_apply_eq,
    complexificationMatrixFamilyEquiv_ofReal]

/-- Scalar extension carries pointwise left and right multiplication to multiplication by
the corresponding entrywise complex matrices. -/
@[simp]
theorem complexifyMatrixFamilyMap_compLeft_mulRightLinearMap_comp_mulLeftLinearMap
    [Fintype m] [Fintype n] {A : Matrix p m ℝ} {B : Matrix n q ℝ} :
    complexifyMatrixFamilyMap
        (((mulRightLinearMap p ℝ B).comp (mulLeftLinearMap n ℝ A)).compLeft ι) =
      ((mulRightLinearMap p ℂ (B.map ofRealHom)).comp
        (mulLeftLinearMap n ℂ (A.map ofRealHom))).compLeft ι := by
  symm
  apply eq_complexifyMatrixFamilyMap_iff.mpr
  intro X
  funext i
  simp only [LinearMap.compLeft_apply, Function.comp_apply, LinearMap.comp_apply,
    mulLeftLinearMap_apply, mulRightLinearMap_apply, Matrix.map_mul]

private theorem compLeft_eq_comp {R τ U V : Type*} [Semiring R]
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    (f : U →ₗ[R] V) (X : τ → U) : f.compLeft τ X = f ∘ X :=
  funext (LinearMap.compLeft_apply f τ X)

/-- If a selected component intertwines two pointwise matrix actions over ℝ, its scalar
extension intertwines the entrywise complexifications of those actions. -/
theorem complexifyMatrixFamilyMap_intertwines_mulLeftRight
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {C : Matrix p p ℝ} {D : Matrix q q ℝ}
    (j : κ) (h : ∀ X, Z (fun i => A * X i * B) j = C * Z X j * D)
    (Y : ι → Matrix m n ℂ) :
    complexifyMatrixFamilyMap Z (fun i => A.map ofRealHom * Y i * B.map ofRealHom) j =
      C.map ofRealHom * complexifyMatrixFamilyMap Z Y j * D.map ofRealHom := by
  let L := ((mulRightLinearMap m ℝ B).comp (mulLeftLinearMap n ℝ A)).compLeft ι
  let M := ((mulRightLinearMap p ℝ D).comp (mulLeftLinearMap q ℝ C)).compLeft κ
  have hcomp (X : ι → Matrix m n ℝ) : (Z.comp L) X j = (M.comp Z) X j := by
    simpa only [L, M, LinearMap.comp_apply, compLeft_eq_comp, Function.comp_def,
      mulLeftLinearMap_apply, mulRightLinearMap_apply] using h X
  have hc : complexifyMatrixFamilyMap (Z.comp L) Y j =
      complexifyMatrixFamilyMap (M.comp Z) Y j := by
    ext a b
    simp only [complexifyMatrixFamilyMap_apply, hcomp]
  simpa only [complexifyMatrixFamilyMap_comp, L, M,
    complexifyMatrixFamilyMap_compLeft_mulRightLinearMap_comp_mulLeftLinearMap,
    LinearMap.comp_apply, compLeft_eq_comp, Function.comp_def,
    mulLeftLinearMap_apply, mulRightLinearMap_apply] using hc

end EpsilonEridani
