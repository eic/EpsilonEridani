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
open scoped minkowskiMatrix

namespace EpsilonEridani

local notation "Mat" => Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3)

variable {ι κ : Type*}

/-- The complex Lorentz matrix is the entrywise real embedding of the real Lorentz matrix. -/
private theorem toComplex_apply (s : LorentzGroup 3) :
    LorentzGroup.toComplex s = s.val.map ofRealHom := rfl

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
  have hCover (s : SL(2, ℂ)) : LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s) =
      (Lorentz.SL2C.toRestrictedLorentzGroup s).val.val.map ofRealHom := by
    have hVal : (Lorentz.SL2C.toRestrictedLorentzGroup s).val = Lorentz.SL2C.toLorentzGroup s := by
      exact congrArg Subtype.val
        (MonoidHom.codRestrict_apply (S := Subgroup (LorentzGroup 3))
          Lorentz.SL2C.toLorentzGroup (LorentzGroup.restricted 3)
          (fun g => (Lorentz.SL2C.toRestrictedLorentzGroup g).property) s)
    rw [toComplex_apply, hVal]
  have hComplex (s : SL(2, ℂ)) :=
    complexifyMatrixFamilyMap_apply_mul_mul_of_intertwines (Z := Z) j
      (hZ (Lorentz.SL2C.toRestrictedLorentzGroup s))
  simpa only [complexifyMatrixFamilyMap_ofReal, tracePart_map] using
    tracePart_family_linearMap_comm_apply_of_lorentzEquivariant (Z := complexifyMatrixFamilyMap Z)
      j (fun s Y => by
        simpa only [hCover, Matrix.transpose_map] using hComplex s Y)
      (fun i => (X i).map ofRealHom)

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
