/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace.Basic
public import Physlib.Relativity.SL2C.Basic
import EpsilonEridani.Mathematics.Data.Matrix.Basis
import PhyslibAlpha.Relativity.Tensors.ComplexTensor.Metrics.Pre

/-!
# Trace projections of Lorentz-equivariant maps

On complex rank-two Lorentz tensors in four dimensions, every linear endomorphism intertwining the
action on two contravariant indices preserves the metric line and the traceless subspace.
The same separation holds for equivariant linear mixing of label-indexed families of these
complex tensor matrices, including maps acting on spacetime indices as well as on labels.
Quark–gluon operator mixing motivates this matrix model.

`map_eq_map_tracePart_of_lorentzInvariant` says that an equivariant linear map with invariant
value at a tensor takes the same value on its trace projection. This refines PhyslibAlpha's
`Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant`.

## References

* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups
open scoped minkowskiMatrix

namespace EpsilonEridani

local notation "Λ(" s ")" => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s)

section Equivariant

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If an equivariant linear map sends a four-dimensional complex rank-two tensor to an
invariant value, it takes the same value on the tensor's metric trace projection. The action
on the two contravariant indices is induced by `Lorentz.SL2C.toLorentzGroup`. -/
theorem map_eq_map_tracePart_of_lorentzInvariant
    {ρ : Representation ℂ SL(2, ℂ) V}
    {f : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ →ₗ[ℂ] V}
    (hf : ∀ s Y, f (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Y *
      (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) = ρ s (f Y))
    {X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ} (hX : ∀ s, ρ s (f X) = f X) :
    f X = f (tracePart ((η).map ofRealHom) X) := by
  let ηℂ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ := (η).map ofRealHom
  have hfixed (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      ρ s (f (tracePart ηℂ Y)) = f (tracePart ηℂ Y) := by
    simp only [tracePart_apply, map_smul]
    rw [← hf, LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose]
  let G := f.comp (tracelessPart ηℂ)
  have hG (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      G (Λ(s) * Y * Λ(s)ᵀ) = ρ s (G Y) := by
    simp only [G, ηℂ, LinearMap.comp_apply, tracelessPart_equivariant_mul_mul_transpose
      (LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose _), hf]
  have hGη : G ηℂ = 0 := by
    simp only [G, ηℂ, LinearMap.comp_apply, tracelessPart_minkowskiMatrix_map, map_zero]
  obtain ⟨c, hc⟩ := _root_.Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant
    (F := G) hG (X := X) (fun s => by
      simp only [G, LinearMap.comp_apply, tracelessPart_apply, map_sub, hX, hfixed])
  rw [hGη, smul_zero] at hc
  simpa only [G, LinearMap.comp_apply, tracelessPart_apply, map_sub, sub_eq_zero] using hc

/-- The trace projection fixes matrices invariant under the four-dimensional Lorentz action on
two contravariant indices induced by `Lorentz.SL2C.toLorentzGroup`. -/
theorem tracePart_eq_self_of_lorentzInvariant
    {M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ}
    (hM : ∀ s : SL(2, ℂ),
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * M *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ = M) :
    tracePart ((η).map ofRealHom) M = M := by
  let ρ := Lorentz.ComplexVector.SL2CRep.tprod Lorentz.ComplexVector.SL2CRep
  let f := Lorentz.contrContrToMatrix.symm.toLinearMap
  have hf (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      f (Λ(s) * Y * Λ(s)ᵀ) = ρ s (f Y) := by
    simp only [f, ρ, LinearEquiv.coe_toLinearMap, Representation.tprod_apply,
      Lorentz.contrContrToMatrix_ρ_symm]
  have hfixed (s : SL(2, ℂ)) : ρ s (f M) = f M :=
    (hf s M).symm.trans (congrArg f (hM s))
  apply Lorentz.contrContrToMatrix.symm.injective
  simpa only [f, LinearEquiv.coe_toLinearMap] using
    (map_eq_map_tracePart_of_lorentzInvariant hf hfixed).symm

/-- An equivariant linear endomorphism of four-dimensional complex rank-two tensors commutes
with the trace projection. The action on the two contravariant indices is induced by
`Lorentz.SL2C.toLorentzGroup`. -/
theorem tracePart_linearMap_comm_apply_of_lorentzEquivariant
    {R : Module.End ℂ (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ)}
    (hR : ∀ (s : SL(2, ℂ)) X,
      R (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * R X *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracePart ((η).map ofRealHom) (R X) =
      R (tracePart ((η).map ofRealHom) X) := by
  let ηℂ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ := (η).map ofRealHom
  have hRη (s : SL(2, ℂ)) : Λ(s) * R ηℂ * Λ(s)ᵀ = R ηℂ := by
    rw [← hR, LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose]
  have hfixed : tracePart ηℂ (R ηℂ) = R ηℂ := tracePart_eq_self_of_lorentzInvariant hRη
  -- The trace of the output is invariant, so it only sees the trace of the input.
  let f := (tracePart ηℂ).comp R
  have hf (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      f (Λ(s) * Y * Λ(s)ᵀ) = f Y := by
    simp only [f, ηℂ, LinearMap.comp_apply, hR, tracePart_mul_mul_transpose
      (LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose _)]
  have hproj := map_eq_map_tracePart_of_lorentzInvariant
    (ρ := Representation.trivial ℂ SL(2, ℂ) _) (f := f) (fun s Y => by simpa using hf s Y)
    (X := X) (fun _ => by simp)
  simp only [f, LinearMap.comp_apply] at hproj
  calc
    tracePart ((η).map ofRealHom) (R X) = tracePart ηℂ (R (tracePart ηℂ X)) := hproj
    _ = R (tracePart ηℂ X) := by
      rw [tracePart_apply ηℂ X, map_smul, map_smul, hfixed]

/-- An equivariant linear endomorphism of four-dimensional complex rank-two tensors commutes
with the traceless projection. The action on the two contravariant indices is induced by
`Lorentz.SL2C.toLorentzGroup`. -/
theorem tracelessPart_linearMap_comm_apply_of_lorentzEquivariant
    {R : Module.End ℂ (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ)}
    (hR : ∀ (s : SL(2, ℂ)) X,
      R (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * R X *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracelessPart ((η).map ofRealHom) (R X) =
      R (tracelessPart ((η).map ofRealHom) X) := by
  rw [tracelessPart_apply, tracelessPart_apply, map_sub,
    tracePart_linearMap_comm_apply_of_lorentzEquivariant hR]

end Equivariant

section Mixing

variable {ι κ : Type*}
  {Z : (ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) →ₗ[ℂ]
    (κ → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ)}

/-- A linear mixing of families of four-dimensional complex tensor matrices
commutes with pointwise trace projection at any output label where it is equivariant. -/
theorem tracePart_family_linearMap_comm_apply_of_lorentzEquivariant
    (j : κ)
    (hZ : ∀ (s : SL(2, ℂ)) X,
      Z (fun i => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X i *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) j =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Z X j *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracePart ((η).map ofRealHom) (Z X j) =
      Z (fun i => tracePart ((η).map ofRealHom) (X i)) j := by
  classical
  let ηℂ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ := (η).map ofRealHom
  let evalMix := (LinearMap.proj j).comp Z
  have hblock (c : ι → ℂ) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      tracePart ηℂ (Z (fun i => c i • Y) j) = Z (fun i => c i • tracePart ηℂ Y) j := by
    let family : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ →ₗ[ℂ]
        (ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :=
      LinearMap.pi fun i => c i • LinearMap.id
    let block := evalMix.comp family
    have hfamily (W : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
        family W = fun i => c i • W := by
      funext i
      simp only [family, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hblockEquiv (s : SL(2, ℂ)) (W : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
        block (Λ(s) * W * Λ(s)ᵀ) = Λ(s) * block W * Λ(s)ᵀ := by
      simpa only [block, evalMix, LinearMap.comp_apply, LinearMap.proj_apply, hfamily,
        Matrix.mul_smul, Matrix.smul_mul] using
        hZ s (fun i => c i • W)
    simpa only [block, evalMix, LinearMap.comp_apply, LinearMap.proj_apply, hfamily] using
      tracePart_linearMap_comm_apply_of_lorentzEquivariant hblockEquiv Y
  have htraceFamily (W : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      (tracePart ηℂ).compLeft ι W = fun i => tracePart ηℂ (W i) := by
    funext i
    simp only [LinearMap.compLeft_apply, Function.comp_apply]
  have htrace : (tracePart ηℂ).comp evalMix = evalMix.comp ((tracePart ηℂ).compLeft ι) := by
    apply ext_linearMap_matrixFamily
    intro a b c
    simpa only [evalMix, LinearMap.comp_apply, LinearMap.proj_apply, htraceFamily,
      ← (tracePart ηℂ).map_smul, Matrix.smul_single, smul_eq_mul, mul_one] using
      hblock c (Matrix.single a b 1)
  simpa only [evalMix, LinearMap.comp_apply, LinearMap.proj_apply, htraceFamily] using
    LinearMap.congr_fun htrace X

/-- A linear mixing of families of four-dimensional complex tensor matrices
commutes with pointwise traceless projection at any output label where it is equivariant. -/
theorem tracelessPart_family_linearMap_comm_apply_of_lorentzEquivariant
    (j : κ)
    (hZ : ∀ (s : SL(2, ℂ)) X,
      Z (fun i => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X i *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) j =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Z X j *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracelessPart ((η).map ofRealHom) (Z X j) =
      Z (fun i => tracelessPart ((η).map ofRealHom) (X i)) j :=
  tracelessPart_family_linearMap_comm_apply_of_tracePart
    (tracePart_family_linearMap_comm_apply_of_lorentzEquivariant j hZ X)

end Mixing

end EpsilonEridani
