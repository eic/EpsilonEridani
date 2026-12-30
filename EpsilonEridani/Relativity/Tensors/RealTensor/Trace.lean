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

private theorem lorentzToComplex_apply (s : LorentzGroup 3) :
    LorentzGroup.toComplex s = s.val.map ofRealHom := rfl

private theorem toRestrictedLorentzGroup_val (s : SL(2, ℂ)) :
    (Lorentz.SL2C.toRestrictedLorentzGroup s).val = Lorentz.SL2C.toLorentzGroup s := by
  rfl

-- Use a function-valued equation when the action is an argument of a mixing map.
private theorem compLeft_mulLeftRight_apply {K : Type*} [Field K] {α : Type*}
    (A B : Mat K) (W : α → Mat K) :
    (LinearMap.mulLeftRight K (A, B)).compLeft α W = fun i => A * W i * B := by
  funext i
  simp only [LinearMap.compLeft_apply, Function.comp_apply, LinearMap.mulLeftRight_apply]

private theorem complexifyMatrixFamilyMap_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)} (s : LorentzGroup 3)
    (hZ : ∀ X j, Z (fun i => s.val * X i * s.valᵀ) j = s.val * Z X j * s.valᵀ)
    (Y : ι → Mat ℂ) (j : κ) :
    complexifyMatrixFamilyMap Z
        (fun i => LorentzGroup.toComplex s * Y i * (LorentzGroup.toComplex s)ᵀ) j =
      LorentzGroup.toComplex s * complexifyMatrixFamilyMap Z Y j *
        (LorentzGroup.toComplex s)ᵀ := by
  let act := LinearMap.mulLeftRight ℝ (s.val, s.valᵀ)
  have h : Z.comp (act.compLeft ι) = (act.compLeft κ).comp Z := by
    apply LinearMap.ext
    intro X
    funext k
    simpa only [LinearMap.comp_apply, act, compLeft_mulLeftRight_apply] using hZ X k
  have hc := congrArg complexifyMatrixFamilyMap h
  simp only [complexifyMatrixFamilyMap_comp, act, complexifyMatrixFamilyMap_mulLeftRight,
    Matrix.transpose_map, ← lorentzToComplex_apply] at hc
  simpa only [LinearMap.comp_apply, compLeft_mulLeftRight_apply] using
    congrFun (LinearMap.congr_fun hc Y) j

/-- A real-linear mixing of families of four-dimensional tensor matrices equivariant under the
restricted Lorentz group commutes with pointwise trace projection for arbitrary input and output
label types. -/
theorem tracePart_real_family_linearMap_comm_apply_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (hZ : ∀ (s : LorentzGroup.restricted 3) X j,
      Z (fun i => s.val.val * X i * s.val.valᵀ) j = s.val.val * Z X j * s.val.valᵀ)
    (X : ι → Mat ℝ) (j : κ) :
    tracePart η (Z X j) = Z (fun i => tracePart η (X i)) j := by
  apply Matrix.map_injective (f := ofRealHom) ofReal_injective
  simpa only [complexifyMatrixFamilyMap_ofReal, tracePart_map] using
    tracePart_family_linearMap_comm_apply_of_lorentzEquivariant (Z := complexifyMatrixFamilyMap Z)
      (fun s => complexifyMatrixFamilyMap_lorentzEquivariant (Lorentz.SL2C.toLorentzGroup s)
        (by simpa only [toRestrictedLorentzGroup_val] using
          hZ (Lorentz.SL2C.toRestrictedLorentzGroup s)))
      (fun i => (X i).map ofRealHom) j

/-- A real-linear mixing of families of four-dimensional tensor matrices equivariant under the
restricted Lorentz group commutes with pointwise traceless projection. -/
theorem tracelessPart_real_family_linearMap_comm_apply_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (hZ : ∀ (s : LorentzGroup.restricted 3) X j,
      Z (fun i => s.val.val * X i * s.val.valᵀ) j = s.val.val * Z X j * s.val.valᵀ)
    (X : ι → Mat ℝ) (j : κ) :
    tracelessPart η (Z X j) = Z (fun i => tracelessPart η (X i)) j := by
  simp only [tracelessPart_apply,
    tracePart_real_family_linearMap_comm_apply_of_lorentzEquivariant hZ]
  simpa only [Pi.sub_def] using congrFun (Z.map_sub X (fun i => tracePart η (X i))).symm j

end EpsilonEridani
