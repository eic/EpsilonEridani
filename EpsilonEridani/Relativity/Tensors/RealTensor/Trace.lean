/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace.Basic
import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace.Equivariant

/-!
# Trace projections of real Lorentz-equivariant maps

A real-linear map mixing families of four-dimensional rank-two tensors commutes with the metric
trace and traceless projections if it intertwines the Lorentz action on the contravariant indices.
This applies to real operator families such as the quark and gluon parts of the energy-momentum
tensor.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

local notation "Mat" => Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3)
local notation "η" => minkowskiMatrix (d := 3)
local notation "ηℂ" => Matrix.map η ofRealHom

variable {ι κ : Type*}

private def complexifyFamily (Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)) :
    (ι → Mat ℂ) →ₗ[ℂ] (κ → Mat ℂ) where
  toFun X j := Matrix.of fun a b => ⟨Z (fun i => (X i).map re) j a b,
    Z (fun i => (X i).map im) j a b⟩
  map_add' X Y := by
    have hre : (fun i => (X i + Y i).map re) =
        (fun i => (X i).map re) + (fun i => (Y i).map re) := by
      ext i a b
      exact add_re _ _
    have him : (fun i => (X i + Y i).map im) =
        (fun i => (X i).map im) + (fun i => (Y i).map im) := by
      ext i a b
      exact add_im _ _
    ext j a b
    apply Complex.ext <;> simp only [of_apply, hre, him, map_add, Pi.add_apply, Matrix.add_apply,
      add_re, add_im]
  map_smul' c X := by
    have hre : (fun i => (c • X i).map re) =
        c.re • (fun i => (X i).map re) - c.im • (fun i => (X i).map im) := by
      ext i a b
      exact mul_re _ _
    have him : (fun i => (c • X i).map im) =
        c.re • (fun i => (X i).map im) + c.im • (fun i => (X i).map re) := by
      ext i a b
      exact mul_im _ _
    ext j a b
    apply Complex.ext <;> simp only [of_apply, hre, him, map_sub, map_add, map_smul, Pi.sub_apply,
      Pi.add_apply, Matrix.sub_apply, Matrix.add_apply, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_re, mul_im]

private theorem complexifyFamily_ofReal (Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ))
    (X : ι → Mat ℝ) (j : κ) :
    complexifyFamily Z (fun i => (X i).map ofRealHom) j = (Z X j).map ofRealHom := by
  have hre : (fun i => ((X i).map ofRealHom).map re) = X := by
    ext i a b
    exact ofReal_re _
  have him : (fun i => ((X i).map ofRealHom).map im) = 0 := by
    ext i a b
    exact ofReal_im (X i a b)
  ext a b
  apply Complex.ext <;> simp only [complexifyFamily, LinearMap.coe_mk, AddHom.coe_mk, of_apply, hre,
    him, map_zero, Pi.zero_apply, Matrix.zero_apply, Matrix.map_apply, ofRealHom_eq_coe,
    ofReal_re, ofReal_im]

private theorem tracePart_ofReal (X : Mat ℝ) :
    tracePart ηℂ (X.map ofRealHom) = (tracePart η X).map ofRealHom := by
  have hη : η⁻¹ = η := inv_eq_left_inv minkowskiMatrix.sq
  have hηℂ : ηℂ⁻¹ = ηℂ := inv_eq_left_inv (by
    rw [← Matrix.map_mul, minkowskiMatrix.sq, Matrix.map_one _ (map_zero _) (map_one _)])
  rw [tracePart_apply, tracePart_apply, hη, hηℂ, ← Matrix.map_mul]
  rw [Matrix.map_smul' _ _ _ (map_mul ofRealHom), ← AddMonoidHom.map_trace ofRealHom,
    map_div₀, map_natCast]

/-- A real Lorentz-equivariant linear mixing of families of four-dimensional tensor matrices
commutes with pointwise trace projection for arbitrary input and output label types. -/
theorem tracePart_map_real_family_eq_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (hZ : ∀ (s : LorentzGroup 3) X j,
      Z (fun i => s.val * X i * s.valᵀ) j = s.val * Z X j * s.valᵀ)
    (X : ι → Mat ℝ) (j : κ) :
    tracePart η (Z X j) = Z (fun i => tracePart η (X i)) j := by
  have hZℂ (s : SL(2, ℂ)) (Y : ι → Mat ℂ) (k : κ) :
      complexifyFamily Z (fun i =>
        LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s) * Y i *
          (LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s))ᵀ) k =
      LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s) * complexifyFamily Z Y k *
        (LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s))ᵀ := by
    let L := Lorentz.SL2C.toLorentzGroup s
    let A := LorentzGroup.toComplex L
    have hmap (U : Mat ℝ) :
        (L.val * U * L.valᵀ).map ofRealHom = A * U.map ofRealHom * Aᵀ := by
      rw [Matrix.map_mul, Matrix.map_mul]
      rfl
    have hreal (W : ι → Mat ℝ) :
        complexifyFamily Z (fun i => A * (W i).map ofRealHom * Aᵀ) k =
          A * ((Z W k).map ofRealHom) * Aᵀ := by
      simp only [← hmap, complexifyFamily_ofReal, hZ]
    let Yre : ι → Mat ℂ := fun i => ((Y i).map re).map ofRealHom
    let Yim : ι → Mat ℂ := fun i => ((Y i).map im).map ofRealHom
    have hsplit : Y = Yre + I • Yim := by
      ext i a b
      exact (mul_comm I _ ▸ re_add_im (Y i a b)).symm
    have hsplitAction :
        (fun i => A * (Yre + I • Yim) i * Aᵀ) =
          (fun i => A * Yre i * Aᵀ) + I • (fun i => A * Yim i * Aᵀ) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    change complexifyFamily Z (fun i => A * Y i * Aᵀ) k =
      A * complexifyFamily Z Y k * Aᵀ
    rw [hsplit, hsplitAction]
    simp only [Yre, Yim, Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, map_add, map_smul, complexifyFamily_ofReal, hreal]
  apply Matrix.map_injective (f := ofRealHom) ofReal_injective
  simpa only [complexifyFamily_ofReal, tracePart_ofReal] using
    tracePart_map_family_eq_of_lorentzEquivariant hZℂ (fun i => (X i).map ofRealHom) j

/-- A real Lorentz-equivariant linear mixing of families of four-dimensional tensor matrices
commutes with pointwise traceless projection. -/
theorem tracelessPart_map_real_family_eq_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (hZ : ∀ (s : LorentzGroup 3) X j,
      Z (fun i => s.val * X i * s.valᵀ) j = s.val * Z X j * s.valᵀ)
    (X : ι → Mat ℝ) (j : κ) :
    tracelessPart η (Z X j) = Z (fun i => tracelessPart η (X i)) j := by
  simp only [tracelessPart_apply, tracePart_map_real_family_eq_of_lorentzEquivariant hZ]
  simpa only [Pi.sub_def] using congrFun (Z.map_sub X (fun i => tracePart η (X i))).symm j

end EpsilonEridani
