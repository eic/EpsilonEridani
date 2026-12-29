/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace.Basic
public import PhyslibAlpha.Relativity.Tensors.ComplexTensor.Metrics.Pre

/-!
# Trace projections of Lorentz-equivariant maps

On complex rank-two Lorentz tensors in four dimensions, every linear endomorphism intertwining the
action on two contravariant indices preserves the metric line and the traceless subspace.
The same separation holds for equivariant linear mixing of label-indexed families of these
complex tensor matrices, including maps acting on spacetime indices as well as on labels.
Quark–gluon operator mixing motivates this matrix model.

PhyslibAlpha supplies the invariant metric line
`Lorentz.ComplexVector.invariants_tprod_eq_span_metricVal` and the characterization
`Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant` of invariant images.

## References

* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

local notation "η" => Matrix.map (minkowskiMatrix (d := 3)) ofRealHom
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
    f X = f (tracePart (minkowskiMatrix.map ofRealHom) X) := by
  have hfixed (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      ρ s (f (tracePart η Y)) = f (tracePart η Y) := by
    have hmetric : Λ(s) * η * Λ(s)ᵀ = η :=
      LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose _
    have h := tracePart_equivariant (Λ := Λ(s)ᵀ)
      (by simpa only [transpose_transpose] using hmetric) Y
    rw [transpose_transpose] at h
    rw [← hf, ← h, tracePart_minkowskiMatrix_toComplex_mul_mul_transpose]
  let G := f.comp (tracelessPart η)
  have hG (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      G (Λ(s) * Y * Λ(s)ᵀ) = ρ s (G Y) := by
    simp only [G, LinearMap.comp_apply, tracelessPart_minkowskiMatrix_toComplex_mul_mul_transpose,
      hf]
  have hGη : G η = 0 := by
    simp only [G, LinearMap.comp_apply, tracelessPart_minkowskiMatrix_map, map_zero]
  obtain ⟨c, hc⟩ := _root_.Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant
    (F := G) hG (X := X) (fun s => by
      simp only [G, LinearMap.comp_apply, tracelessPart_apply, map_sub, hX, hfixed])
  rw [hGη, smul_zero] at hc
  simpa only [G, LinearMap.comp_apply, tracelessPart_apply, map_sub, sub_eq_zero] using hc

/-- An equivariant linear endomorphism of four-dimensional complex rank-two tensors commutes
with the trace projection. The action on the two contravariant indices is induced by
`Lorentz.SL2C.toLorentzGroup`. -/
theorem tracePart_map_eq_of_lorentzEquivariant
    {R : Module.End ℂ (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ)}
    (hR : ∀ (s : SL(2, ℂ)) X,
      R (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * R X *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracePart (minkowskiMatrix.map ofRealHom) (R X) =
      R (tracePart (minkowskiMatrix.map ofRealHom) X) := by
  have hRη (s : SL(2, ℂ)) : Λ(s) * R η * Λ(s)ᵀ = R η := by
    rw [← hR, LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose]
  obtain ⟨c, hc⟩ := Representation.exists_eq_smul_of_invariants_eq_span
    Lorentz.ComplexVector.invariants_tprod_eq_span_metricVal
    (x := Lorentz.contrContrToMatrix.symm (R η)) fun s => by
      simp only [Representation.tprod_apply, Lorentz.contrContrToMatrix_ρ_symm, hRη]
  have hmetric : R η = c • η := by
    simpa only [map_smul, Lorentz.ComplexVector.metricVal, LinearEquiv.apply_symm_apply] using
      congrArg Lorentz.contrContrToMatrix hc
  -- The trace of the output is invariant, so it only sees the trace of the input.
  let f := (tracePart η).comp R
  have hf (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      f (Λ(s) * Y * Λ(s)ᵀ) = f Y := by
    simp only [f, LinearMap.comp_apply, hR, tracePart_minkowskiMatrix_toComplex_mul_mul_transpose]
  have hproj := map_eq_map_tracePart_of_lorentzInvariant
    (ρ := Representation.trivial ℂ SL(2, ℂ) _) (f := f) (fun s Y => by simpa using hf s Y)
    (X := X) (fun _ => by simp)
  simp only [f, LinearMap.comp_apply] at hproj
  rw [hproj]
  have hfixed : tracePart η (R η) = R η := by
    rw [hmetric, map_smul, tracePart_minkowskiMatrix_map]
  rw [tracePart_apply η X, map_smul, map_smul, hfixed]

end Equivariant

section Mixing

variable {ι κ : Type*}
  {Z : (ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) →ₗ[ℂ]
    (κ → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ)}

/-- A Lorentz-equivariant linear mixing of families of four-dimensional complex tensor matrices
commutes with pointwise trace projection for arbitrary input and output label types. -/
theorem tracePart_map_family_eq_of_lorentzEquivariant
    (hZ : ∀ (s : SL(2, ℂ)) X j,
      Z (fun i => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X i *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) j =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Z X j *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) (j : κ) :
    tracePart (minkowskiMatrix.map ofRealHom) (Z X j) =
      Z (fun i => tracePart (minkowskiMatrix.map ofRealHom) (X i)) j := by
  classical
  let evalMix := (LinearMap.proj j).comp Z
  have hblock (c : ι → ℂ) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      tracePart η (Z (fun i => c i • Y) j) = Z (fun i => c i • tracePart η Y) j := by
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
        hZ s (fun i => c i • W) j
    simpa only [block, evalMix, LinearMap.comp_apply, LinearMap.proj_apply, hfamily] using
      tracePart_map_eq_of_lorentzEquivariant hblockEquiv Y
  have hproject (W : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      (tracePart η).compLeft ι W = fun i => tracePart η (W i) := by
    funext i
    rw [LinearMap.compLeft_apply, Function.comp_apply]
  have htrace : (tracePart η).comp evalMix = evalMix.comp ((tracePart η).compLeft ι) := by
    let e : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) (ι → ℂ) ≃ₗ[ℂ]
        (ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) := Matrix.piLinearEquiv ℂ
    apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
    apply Matrix.ext_linearMap
    intro a b
    apply LinearMap.ext
    intro c
    have hsingle : e (Matrix.single a b c) = fun i => c i • Matrix.single a b 1 := by
      funext i
      simp only [e, Matrix.piLinearEquiv_apply, AddEquiv.toFun_eq_coe, Matrix.piAddEquiv_apply,
        Matrix.smul_single, smul_eq_mul, mul_one]
      simpa only [LinearMap.coe_proj, Function.eval] using
        Matrix.map_single a b c (LinearMap.proj (R := ℂ) i)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.singleLinearMap_apply,
      hsingle, evalMix, LinearMap.proj_apply, hproject, map_smul] using
      hblock c (Matrix.single a b 1)
  simpa only [evalMix, LinearMap.comp_apply, LinearMap.proj_apply, hproject] using
    LinearMap.congr_fun htrace X

/-- A Lorentz-equivariant linear mixing of families of four-dimensional complex tensor matrices
commutes with pointwise traceless projection. -/
theorem tracelessPart_map_family_eq_of_lorentzEquivariant
    (hZ : ∀ (s : SL(2, ℂ)) X j,
      Z (fun i => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X i *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) j =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Z X j *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) (j : κ) :
    tracelessPart (minkowskiMatrix.map ofRealHom) (Z X j) =
      Z (fun i => tracelessPart (minkowskiMatrix.map ofRealHom) (X i)) j := by
  simp only [tracelessPart_apply, tracePart_map_family_eq_of_lorentzEquivariant hZ]
  simpa only [Pi.sub_def] using congrFun (Z.map_sub X (fun i => tracePart η (X i))).symm j

end Mixing

end EpsilonEridani
