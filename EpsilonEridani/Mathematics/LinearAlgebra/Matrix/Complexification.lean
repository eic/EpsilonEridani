/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Matrix.Basic
public import EpsilonEridani.Mathematics.LinearAlgebra.Complexification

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

-- Flatten only the indices. Neither the label type nor the matrix index types need be finite.
private def matrixFamilyCoordinates (R : Type*) [Semiring R] :
    (ι → Matrix m n R) ≃ₗ[R] (ι × m × n → R) :=
  ((LinearEquiv.curry R R ι (m × n)).trans
    (LinearEquiv.piCongrRight fun _ =>
      (LinearEquiv.curry R R m n).trans (Matrix.ofLinearEquiv R))).symm

private theorem matrixFamilyCoordinates_apply {R : Type*} [Semiring R]
    (X : ι → Matrix m n R) (i : ι × m × n) :
    matrixFamilyCoordinates R X i = X i.1 i.2.1 i.2.2 := rfl

private theorem matrixFamilyCoordinates_symm_apply {R : Type*} [Semiring R]
    (f : ι × m × n → R) (i : ι) (a : m) (b : n) :
    (matrixFamilyCoordinates R).symm f i a b = f (i, a, b) := rfl

private theorem matrixFamilyCoordinates_symm_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R → S) (X : ι → Matrix m n R) :
    (matrixFamilyCoordinates S).symm (fun i => f (matrixFamilyCoordinates R X i)) =
      fun i => (X i).map f := by
  ext i a b
  simp only [matrixFamilyCoordinates_symm_apply, matrixFamilyCoordinates_apply, Matrix.map_apply]

/-- Pair the real and imaginary entries of a complexified matrix family, using function
coordinates indexed by labels, rows and columns. -/
def complexificationMatrixFamilyEquiv :
    Complexification (ι → Matrix m n ℝ) ≃ₗ[ℂ] (ι → Matrix m n ℂ) :=
  let e : Complexification (ι → Matrix m n ℝ) ≃ₗ[ℂ] Complexification (ι × m × n → ℝ) :=
    LinearEquiv.ofLinearMap (re₁₂ := RingHomInvPair.ids) (re₂₁ := RingHomInvPair.ids)
      (matrixFamilyCoordinates ℝ).toLinearMap.complexify
      (matrixFamilyCoordinates ℝ).symm.toLinearMap.complexify
      (by rw [← LinearMap.complexify_comp, LinearEquiv.comp_symm, LinearMap.complexify_id])
      (by rw [← LinearMap.complexify_comp, LinearEquiv.symm_comp, LinearMap.complexify_id])
  e.trans (complexificationPiEquiv.trans (matrixFamilyCoordinates ℂ).symm)

/-- The coordinate equivalence pairs the entries at each label, row and column. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_apply {z : Complexification (ι → Matrix m n ℝ)}
    (i : ι) (a : m) (b : n) :
    complexificationMatrixFamilyEquiv z i a b = ⟨z.re i a b, z.im i a b⟩ := by
  simp only [complexificationMatrixFamilyEquiv, LinearEquiv.trans_apply,
    matrixFamilyCoordinates_symm_apply, LinearEquiv.coe_ofLinearMap, complexificationPiEquiv_apply,
    LinearMap.complexify_apply_re, LinearMap.complexify_apply_im, LinearEquiv.coe_toLinearMap,
    matrixFamilyCoordinates_apply]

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
  (((matrixFamilyCoordinates ℂ).symm.arrowCongr
    (matrixFamilyCoordinates ℂ).symm).restrictScalars ℝ).toLinearMap ∘ₗ
    complexifyPiMap ∘ₗ
    ((matrixFamilyCoordinates ℝ).arrowCongr (matrixFamilyCoordinates ℝ)).toLinearMap

/-- Scalar extension in matrix coordinates is the transport of `LinearMap.complexify`. -/
theorem complexifyMatrixFamilyMap_def {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)} :
    complexifyMatrixFamilyMap Z =
      complexificationMatrixFamilyEquiv.arrowCongr complexificationMatrixFamilyEquiv
        Z.complexify := by
  ext X j a b
  have hre := matrixFamilyCoordinates_symm_map re X
  have him := matrixFamilyCoordinates_symm_map im X
  simp only [matrixFamilyCoordinates_apply] at hre him
  simp only [complexifyMatrixFamilyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, complexifyPiMap_def, LinearEquiv.arrowCongr_apply,
    complexificationPiEquiv_apply, complexificationMatrixFamilyEquiv_apply,
    LinearMap.complexify_apply_re, LinearMap.complexify_apply_im,
    complexificationMatrixFamilyEquiv_symm_re, complexificationMatrixFamilyEquiv_symm_im,
    matrixFamilyCoordinates_symm_apply, LinearEquiv.symm_symm,
    complexificationPiEquiv_symm_re, complexificationPiEquiv_symm_im,
    hre, him, matrixFamilyCoordinates_apply]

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
theorem complexifyMatrixFamilyMap_mulLeftRight {A B : Matrix m m ℝ}
    [Fintype m] :
    complexifyMatrixFamilyMap ((LinearMap.mulLeftRight ℝ (A, B)).compLeft ι) =
      (LinearMap.mulLeftRight ℂ (A.map ofRealHom, B.map ofRealHom)).compLeft ι := by
  symm
  apply eq_complexifyMatrixFamilyMap_iff.mpr
  intro X
  funext i
  simp only [LinearMap.compLeft_apply, Function.comp_apply, LinearMap.mulLeftRight_apply,
    Matrix.map_mul]

end EpsilonEridani
