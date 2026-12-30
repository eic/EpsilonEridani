/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import Physlib.Relativity.LorentzGroup.Restricted.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.BaseChange
import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace.Equivariant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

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
open scoped minkowskiMatrix

namespace EpsilonEridani

local notation "Mat" => Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3)

/-- The complex matrix of a Lorentz transformation is obtained by mapping its real entries. -/
theorem lorentzGroup_toComplex_apply {d : ℕ} (Λ : LorentzGroup d) :
    LorentzGroup.toComplex Λ = Λ.val.map ofRealHom := by
  simp only [LorentzGroup.toComplex, MonoidHom.coe_mk, OneHom.coe_mk]

variable {ι κ : Type*}

/-- A real-linear mixing of families of four-dimensional tensor matrices commutes with pointwise
trace projection at any output label where it is equivariant under the restricted Lorentz group. -/
theorem tracePart_real_family_linearMap_comm_apply_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (j : κ)
    (hZ : ∀ (s : LorentzGroup.restricted 3) X,
      Z (fun i => s.val.val * X i * s.val.valᵀ) j = s.val.val * Z X j * s.val.valᵀ)
    (X : ι → Mat ℝ) :
    tracePart (η : Mat ℝ) (Z X j) = Z (fun i => tracePart (η : Mat ℝ) (X i)) j := by
  apply Matrix.map_injective (f := ofRealHom) ofReal_injective
  have hAlgebraMap : algebraMap ℝ ℂ = ofRealHom :=
    RingHom.ext fun x => (congrFun coe_algebraMap x).trans (ofRealHom_eq_coe x).symm
  have hCover (s : SL(2, ℂ)) : LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s) =
      (Lorentz.SL2C.toRestrictedLorentzGroup s).val.val.map ofRealHom := by
    simp only [lorentzGroup_toComplex_apply,
      Lorentz.SL2C.toLorentzGroup_apply_coe, Lorentz.SL2C.toRestrictedLorentzGroup_apply_coe_coe]
  have hComplex (s : SL(2, ℂ)) :=
    linearMapLeftRightHom_apply_mul_mul_of_intertwines (S := ℂ) (Z := Z) j
      (hZ (Lorentz.SL2C.toRestrictedLorentzGroup s))
  let Zℂ := (isBaseChange_algebraMapMatrixFamily (S := ℂ)).linearMapLeftRightHom
    (algebraMapMatrixFamily (S := ℂ)) Z
  have hTraceFamily :
      (fun i => tracePart ((η : Mat ℝ).map ofRealHom) (algebraMapMatrixFamily X i)) =
        algebraMapMatrixFamily (fun i => tracePart (η : Mat ℝ) (X i)) := by
    funext i
    simp only [algebraMapMatrixFamily_apply_apply, hAlgebraMap, tracePart_map]
  have hTrace :=
    tracePart_family_linearMap_comm_apply_of_lorentzEquivariant (Z := Zℂ)
      j (fun s Y => by
        simpa only [hCover, Matrix.transpose_map, hAlgebraMap] using hComplex s Y)
      (algebraMapMatrixFamily X)
  rw [hTraceFamily] at hTrace
  simp only [Zℂ, IsBaseChange.linearMapLeftRightHom_comp_apply] at hTrace
  simpa only [algebraMapMatrixFamily_apply_apply, hAlgebraMap, tracePart_map] using hTrace

/-- A real-linear mixing of families of four-dimensional tensor matrices commutes with pointwise
traceless projection at any output label where it is equivariant under the restricted Lorentz
group. -/
theorem tracelessPart_real_family_linearMap_comm_apply_of_lorentzEquivariant
    {Z : (ι → Mat ℝ) →ₗ[ℝ] (κ → Mat ℝ)}
    (j : κ)
    (hZ : ∀ (s : LorentzGroup.restricted 3) X,
      Z (fun i => s.val.val * X i * s.val.valᵀ) j = s.val.val * Z X j * s.val.valᵀ)
    (X : ι → Mat ℝ) :
    tracelessPart (η : Mat ℝ) (Z X j) = Z (fun i => tracelessPart (η : Mat ℝ) (X i)) j := by
  simp only [tracelessPart_apply,
    tracePart_real_family_linearMap_comm_apply_of_lorentzEquivariant j hZ]
  simpa only [Pi.sub_def] using
    congrFun (Z.map_sub X (fun i => tracePart (η : Mat ℝ) (X i))).symm j

end EpsilonEridani
