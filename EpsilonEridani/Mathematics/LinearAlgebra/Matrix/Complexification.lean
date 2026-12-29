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
def matrixFamilyComplexification :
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
theorem matrixFamilyComplexification_apply {z : Complexification (ι → Matrix m n ℝ)}
    (i : ι) (a : m) (b : n) :
    matrixFamilyComplexification z i a b = ⟨z.re i a b, z.im i a b⟩ := by rfl

/-- Under the coordinate equivalence, the real embedding is entrywise coercion to ℂ. -/
@[simp]
theorem matrixFamilyComplexification_ofReal {X : ι → Matrix m n ℝ} :
    matrixFamilyComplexification (Complexification.ofReal X) = fun i => (X i).map ofRealHom := by
  ext i a b
  apply Complex.ext <;> simp only [matrixFamilyComplexification_apply, Complexification.ofReal_re,
    Complexification.ofReal_im, Pi.zero_apply, Matrix.zero_apply, Matrix.map_apply,
    ofRealHom_eq_coe, ofReal_re, ofReal_im]

/-- Scalar extension of a map between real matrix families in complex matrix coordinates. -/
def complexifyMatrixFamily {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)} :
    (ι → Matrix m n ℂ) →ₗ[ℂ] (κ → Matrix p q ℂ) :=
  matrixFamilyComplexification.arrowCongr matrixFamilyComplexification Z.complexify

/-- Scalar extension agrees with the original map on real matrix families. -/
@[simp]
theorem complexifyMatrixFamily_ofReal {Z : (ι → Matrix m n ℝ) →ₗ[ℝ] (κ → Matrix p q ℝ)}
    {X : ι → Matrix m n ℝ} :
    complexifyMatrixFamily (Z := Z) (fun i => (X i).map ofRealHom) =
      fun j => (Z X j).map ofRealHom := by
  rw [← matrixFamilyComplexification_ofReal, complexifyMatrixFamily, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply, LinearMap.complexify_ofReal, matrixFamilyComplexification_ofReal]

end EpsilonEridani
