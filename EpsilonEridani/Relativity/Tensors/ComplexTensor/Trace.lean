/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import Mathlib.LinearAlgebra.Matrix.Module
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
open scoped Matrix.Module

namespace EpsilonEridani

/-- The trace projection fixes the complexified Minkowski matrix in any spacetime dimension. -/
@[simp]
theorem tracePart_metric {d : ℕ} :
    tracePart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      minkowskiMatrix.map ofRealHom :=
  tracePart_self (det_ne_zero_of_left_inverse LorentzGroup.minkowskiMatrix_map_mul_self)
    (by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.one_add, Nat.cast_ne_zero]
      exact Nat.succ_ne_zero d)

/-- The trace projection is invariant under the Lorentz action on two contravariant indices. -/
@[simp]
theorem tracePart_lorentzTransform {d : ℕ} (s : LorentzGroup d)
    (X : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℂ) :
    tracePart (minkowskiMatrix.map ofRealHom)
      (LorentzGroup.toComplex s * X * (LorentzGroup.toComplex s)ᵀ) =
        tracePart (minkowskiMatrix.map ofRealHom) X := by
  have h := trace_inv_mul_transpose_mul_mul
    (Λ := (LorentzGroup.toComplex s)ᵀ) (g := minkowskiMatrix.map ofRealHom)
    (by simpa only [transpose_transpose] using
      LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose s) X
  rw [transpose_transpose] at h
  rw [tracePart_apply, tracePart_apply, h]

local notation "η" => Matrix.map (minkowskiMatrix (d := 3)) ofRealHom
local notation "Λ(" s ")" => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s)

section Equivariant

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- At a tensor whose image under an equivariant linear map is invariant, the map has the same
value as on the metric trace projection of that tensor. -/
theorem map_eq_map_tracePart_of_lorentzInvariant
    {ρ : Representation ℂ SL(2, ℂ) V}
    {f : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ →ₗ[ℂ] V}
    (hf : ∀ s Y, f (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Y *
      (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) = ρ s (f Y))
    {X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ} (hX : ∀ s, ρ s (f X) = f X) :
    f X = f (tracePart (minkowskiMatrix.map ofRealHom) X) := by
  have hfixed (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      ρ s (f (tracePart η Y)) = f (tracePart η Y) := by
    rw [← hf, tracePart_apply, Matrix.mul_smul, Matrix.smul_mul,
      LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose]
  -- Subtract the map through the trace projection so that the residual kills the metric.
  let G := f - f.comp (tracePart η)
  have hG (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      G (Λ(s) * Y * Λ(s)ᵀ) = ρ s (G Y) := by
    simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, hf, tracePart_lorentzTransform,
      map_sub, hfixed]
  have hGη : G η = 0 := by
    simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, tracePart_metric, sub_self]
  obtain ⟨c, hc⟩ := _root_.Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant
    (F := G) hG (X := X) (fun s => by
      simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hX, hfixed])
  rw [hGη, smul_zero] at hc
  simpa only [G, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero] using hc

/-- A Lorentz-equivariant linear map of complex rank-two tensors commutes with the trace
projection. The action is the pushforward on the two contravariant indices. -/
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
    simp only [f, LinearMap.comp_apply, hR, tracePart_lorentzTransform]
  have hproj := map_eq_map_tracePart_of_lorentzInvariant
    (ρ := Representation.trivial ℂ SL(2, ℂ) _) (f := f) (fun s Y => by simpa using hf s Y)
    (X := X) (fun _ => by simp)
  simp only [f, LinearMap.comp_apply] at hproj
  rw [hproj]
  have hfixed : tracePart η (R η) = R η := by rw [hmetric, map_smul, tracePart_metric]
  rw [tracePart_apply η X, map_smul, map_smul, hfixed]

end Equivariant

section Mixing

private theorem matrixFamily_ext {ι m n K V : Type*}
    [Finite m] [Finite n] [DecidableEq m] [DecidableEq n] [Field K]
    [AddCommGroup V] [Module K V] {f g : (ι → Matrix m n K) →ₗ[K] V}
    (h : ∀ (c : ι → K) a b, f (fun i => c i • Matrix.single a b 1) =
      g (fun i => c i • Matrix.single a b 1)) : f = g := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  apply LinearMap.ext
  intro X
  let entry (a : m) (b : n) : ι → Matrix m n K := fun i => X i a b • Matrix.single a b 1
  have hX : (∑ a, ∑ b, entry a b) = X := by
    funext i
    simpa only [Finset.sum_apply, entry, Matrix.smul_single, smul_eq_mul, mul_one] using
      (Matrix.matrix_eq_sum_single (X i)).symm
  rw [← hX]
  simp only [map_sum, entry, h]

variable {ι κ : Type*}
  {Z : (ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) →ₗ[ℂ]
    (κ → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ)}

/-- A Lorentz-equivariant linear mixing of families of four-dimensional complex tensor matrices
commutes with pointwise trace projection for arbitrary input and output label types. -/
theorem tracePart_mix_eq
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
  have evalMix_apply (W : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) : evalMix W = Z W j := by
    simp only [evalMix, LinearMap.comp_apply, LinearMap.proj_apply]
  have hblock (c : ι → ℂ) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      tracePart η (Z (fun i => c i • Y) j) = Z (fun i => c i • tracePart η Y) j := by
    let block : Module.End ℂ (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :=
      evalMix.comp (LinearMap.pi fun i => c i • LinearMap.id)
    have block_apply (W : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
        block W = Z (fun i => c i • W) j := by
      simp only [block, LinearMap.comp_apply, evalMix_apply]
      apply congrArg (fun U : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ => Z U j)
      funext i
      simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hblockEquiv (s : SL(2, ℂ)) (W : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
        block (Λ(s) * W * Λ(s)ᵀ) = Λ(s) * block W * Λ(s)ᵀ := by
      simpa only [block_apply, Matrix.mul_smul, Matrix.smul_mul] using hZ s (fun i => c i • W) j
    simpa only [block_apply] using tracePart_map_eq_of_lorentzEquivariant hblockEquiv Y
  have tracePart_compLeft_apply (W : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      (tracePart η).compLeft ι W = fun i => tracePart η (W i) := by
    funext i
    rw [LinearMap.compLeft_apply, Function.comp_apply]
  have htrace : (tracePart η).comp evalMix = evalMix.comp ((tracePart η).compLeft ι) := by
    apply matrixFamily_ext
    intro c a b
    simpa only [LinearMap.comp_apply, evalMix_apply, tracePart_compLeft_apply, map_smul] using
      hblock c (Matrix.single a b 1)
  simpa only [LinearMap.comp_apply, evalMix_apply, tracePart_compLeft_apply]
    using LinearMap.congr_fun htrace X

/-- A Lorentz-equivariant linear mixing of families of four-dimensional complex tensor matrices
commutes with pointwise traceless projection. -/
theorem tracelessPart_mix_eq
    (hZ : ∀ (s : SL(2, ℂ)) X j,
      Z (fun i => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * X i *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ) j =
      LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s) * Z X j *
        (LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s))ᵀ)
    (X : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) (j : κ) :
    tracelessPart (minkowskiMatrix.map ofRealHom) (Z X j) =
      Z (fun i => tracelessPart (minkowskiMatrix.map ofRealHom) (X i)) j := by
  simp only [tracelessPart_apply, tracePart_mix_eq hZ]
  simpa only [Pi.sub_def] using congrFun (Z.map_sub X (fun i => tracePart η (X i))).symm j

end Mixing

section LabelMixing

variable {ι n R K : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [CommRing R] [Field K] [Algebra R K]

/-- The metric trace projection commutes with scalar matrix mixing on the labels of a tensor
family. The coefficients can lie in a scalar ring of the tensor field. -/
theorem tracePart_matrix_smul (g : Matrix n n K) (Z : Matrix ι ι R)
    (X : ι → Matrix n n K) (j : ι) :
    tracePart g ((Z • X) j) = (Z • fun i => tracePart g (X i)) j := by
  exact congrFun (((tracePart g).restrictScalars R).mapMatrixModule ι |>.map_smul Z X) j

/-- The metric traceless projection commutes with scalar matrix mixing on the labels of a
tensor family. -/
theorem tracelessPart_matrix_smul (g : Matrix n n K) (Z : Matrix ι ι R)
    (X : ι → Matrix n n K) (j : ι) :
    tracelessPart g ((Z • X) j) = (Z • fun i => tracelessPart g (X i)) j := by
  exact congrFun (((tracelessPart g).restrictScalars R).mapMatrixModule ι |>.map_smul Z X) j

end LabelMixing

end EpsilonEridani
