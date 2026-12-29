/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import Physlib.Relativity.LorentzGroup.Restricted.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Complexification
import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace.Equivariant

/-!
# Trace projections of real Lorentz-equivariant maps

A real-linear map mixing families of four-dimensional rank-two tensors commutes with the metric
trace and traceless projections if it intertwines the restricted Lorentz action on the contravariant
indices. The families consist of real-valued tensor matrices with arbitrary labels. The mixing
of the quark and gluon parts of the energy-momentum tensor motivates this model.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

local notation "Mat" => Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3)
local notation "η" => minkowskiMatrix (d := 3)

variable {ι κ : Type*}

/-- The trace projection is invariant under the real Lorentz action on two contravariant
indices. -/
@[simp]
theorem tracePart_minkowskiMatrix_mul_mul_transpose {d : ℕ} (s : LorentzGroup d)
    (X : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    tracePart minkowskiMatrix (s.val * X * s.valᵀ) = tracePart minkowskiMatrix X := by
  simpa only [transpose_transpose] using
    tracePart_transpose_mul_mul (Λ := s.valᵀ)
      (by simpa only [transpose_transpose] using
        LorentzGroup.mul_minkowskiMatrix_mul_transpose (Λ := s)) X

/-- The traceless projection commutes with the real Lorentz action on two contravariant
indices. -/
@[simp]
theorem tracelessPart_minkowskiMatrix_mul_mul_transpose {d : ℕ} (s : LorentzGroup d)
    (X : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    tracelessPart minkowskiMatrix (s.val * X * s.valᵀ) =
      s.val * tracelessPart minkowskiMatrix X * s.valᵀ := by
  simpa only [transpose_transpose] using
    tracelessPart_equivariant (Λ := s.valᵀ)
      (by simpa only [transpose_transpose] using
        LorentzGroup.mul_minkowskiMatrix_mul_transpose (Λ := s)) X

private theorem complexifyMatrixFamily_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)} (s : LorentzGroup 3)
    (hZ : ∀ X j, Z (fun i => s.val * X i * s.valᵀ) j = s.val * Z X j * s.valᵀ)
    (Y : ι → Mat ℂ) (j : κ) :
    complexifyMatrixFamily Z
        (fun i => LorentzGroup.toComplex s * Y i * (LorentzGroup.toComplex s)ᵀ) j =
      LorentzGroup.toComplex s * complexifyMatrixFamily Z Y j *
        (LorentzGroup.toComplex s)ᵀ := by
  let A := LorentzGroup.toComplex s
  let act := LinearMap.mulLeftRight ℂ (A, Aᵀ)
  let e : TauCeti.Complexification (ι → Mat ℝ) ≃ₗ[ℂ] (ι → Mat ℂ) :=
    complexificationMatrixFamilyEquiv
  let Zℂ := complexifyMatrixFamily Z
  have hact (W : ι → Mat ℂ) : act.compLeft ι W = fun i => A * W i * Aᵀ := by
    funext i
    rw [LinearMap.compLeft_apply, Function.comp_apply]
    simp only [act, LinearMap.mulLeftRight_apply]
  have hmap (U : Mat ℝ) :
      (s.val * U * s.valᵀ).map ofRealHom = A * U.map ofRealHom * Aᵀ := by
    simp only [A, LorentzGroup.toComplex, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_mul,
      Matrix.transpose_map]
  have h : (Zℂ.comp (act.compLeft ι)).comp e.toLinearMap =
      ((act.compLeft κ).comp Zℂ).comp e.toLinearMap := by
    apply TauCeti.Complexification.ext_ofReal
    intro X
    funext k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      complexificationMatrixFamilyEquiv_ofReal, hact, LinearMap.compLeft_apply, Function.comp_apply,
      act, LinearMap.mulLeftRight_apply, ← hmap, Zℂ, complexifyMatrixFamily_ofReal, hZ]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    hact, LinearMap.compLeft_apply, Function.comp_apply, act, LinearMap.mulLeftRight_apply,
    A, Zℂ] using congrFun (LinearMap.congr_fun h (e.symm Y)) j

/-- A real-linear mixing of families of four-dimensional tensor matrices equivariant under the
restricted Lorentz group commutes with pointwise trace projection for arbitrary input and output
label types. -/
theorem tracePart_map_real_family_eq_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (hZ : ∀ (s : LorentzGroup.restricted 3) X j,
      Z (fun i => s.val.val * X i * s.val.valᵀ) j = s.val.val * Z X j * s.val.valᵀ)
    (X : ι → Mat ℝ) (j : κ) :
    tracePart η (Z X j) = Z (fun i => tracePart η (X i)) j := by
  apply Matrix.map_injective (f := ofRealHom) ofReal_injective
  simpa only [complexifyMatrixFamily_ofReal, tracePart_map] using
    tracePart_map_family_eq_of_lorentzEquivariant (Z := complexifyMatrixFamily Z)
      (fun s => complexifyMatrixFamily_lorentzEquivariant (Lorentz.SL2C.toLorentzGroup s)
        (hZ (Lorentz.SL2C.toRestrictedLorentzGroup s)))
      (fun i => (X i).map ofRealHom) j

/-- A real-linear mixing of families of four-dimensional tensor matrices equivariant under the
restricted Lorentz group commutes with pointwise traceless projection. -/
theorem tracelessPart_map_real_family_eq_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (hZ : ∀ (s : LorentzGroup.restricted 3) X j,
      Z (fun i => s.val.val * X i * s.val.valᵀ) j = s.val.val * Z X j * s.val.valᵀ)
    (X : ι → Mat ℝ) (j : κ) :
    tracelessPart η (Z X j) = Z (fun i => tracelessPart η (X i)) j := by
  simp only [tracelessPart_apply, tracePart_map_real_family_eq_of_lorentzEquivariant hZ]
  simpa only [Pi.sub_def] using congrFun (Z.map_sub X (fun i => tracePart η (X i))).symm j

end EpsilonEridani
