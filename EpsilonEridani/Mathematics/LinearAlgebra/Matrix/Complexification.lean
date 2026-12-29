/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.LinearAlgebra.Complex.Complexification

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

/-- Pair the real and imaginary entries of a complexified matrix family. -/
def complexificationMatrixFamilyEquiv :
    Complexification (ι → Matrix m n ℝ) ≃ₗ[ℂ] (ι → Matrix m n ℂ) where
  toFun z i := Matrix.of fun a b => ⟨z.re i a b, z.im i a b⟩
  invFun X := ⟨fun i => (X i).map re, fun i => (X i).map im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' z w := by
    ext i a b
    apply Complex.ext <;>
      simp only [Matrix.of_apply, Complexification.add_re, Complexification.add_im, Pi.add_apply,
        Matrix.add_apply, add_re, add_im]
  map_smul' c z := by
    ext i a b
    apply Complex.ext <;>
      simp only [Matrix.of_apply, Complexification.smul_re, Complexification.smul_im, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, RingHom.id_apply, mul_re, mul_im]
    rw [add_comm]

/-- The coordinate equivalence pairs the entries at each label, row and column. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_apply {z : Complexification (ι → Matrix m n ℝ)}
    (i : ι) (a : m) (b : n) :
    complexificationMatrixFamilyEquiv z i a b = ⟨z.re i a b, z.im i a b⟩ := by rfl

/-- The inverse coordinate equivalence takes the real part entrywise. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_symm_re (X : ι → Matrix m n ℂ) :
    (complexificationMatrixFamilyEquiv.symm X).re = fun i => (X i).map re := by rfl

/-- The inverse coordinate equivalence takes the imaginary part entrywise. -/
@[simp]
theorem complexificationMatrixFamilyEquiv_symm_im (X : ι → Matrix m n ℂ) :
    (complexificationMatrixFamilyEquiv.symm X).im = fun i => (X i).map im := by rfl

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
      ((ι → Matrix m n ℂ) →ₗ[ℂ] (κ → Matrix p q ℂ)) where
  toFun Z :=
    complexificationMatrixFamilyEquiv.arrowCongr complexificationMatrixFamilyEquiv Z.complexify
  map_add' Z W := by
    apply LinearMap.ext
    intro X
    simp only [LinearEquiv.arrowCongr_apply, LinearMap.complexify_add, LinearMap.add_apply, map_add]
  map_smul' r Z := by
    apply LinearMap.ext
    intro X
    simp only [LinearEquiv.arrowCongr_apply, LinearMap.complexify_smul, LinearMap.smul_apply,
      RingHom.id_apply]
    exact LinearMap.map_smul_of_tower complexificationMatrixFamilyEquiv.toLinearMap r _

/-- Scalar extension in matrix coordinates is the transport of `LinearMap.complexify`. -/
theorem complexifyMatrixFamilyMap_def (Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)) :
    complexifyMatrixFamilyMap Z =
      complexificationMatrixFamilyEquiv.arrowCongr complexificationMatrixFamilyEquiv
        Z.complexify := by rfl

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
    (W : (κ → Matrix p q ℝ) →ₗ[ℝ] (τ → Matrix u v ℝ))
    (Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)) :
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

end EpsilonEridani
