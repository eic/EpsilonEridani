/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Relativity.Tensors.ComplexTensor.Trace

/-!
# Lorentz sectors of energy-momentum tensor mixing

In four dimensions a Lorentz-covariant linear mixing of rank-two operator insertions
preserves the trace and traceless sectors separately. The input labels can include the
quark singlet and gluon, with Lorentz transformations acting only on the spacetime indices.
The result holds for linear mixing at fixed scale and scheme, including mixing that acts on
the spacetime indices. `tracePart_mix_eq` and `tracelessPart_mix_eq` state that the mixing map
commutes with the trace and traceless projections, respectively.

## References

* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

open Complex EpsilonEridani Matrix MatrixGroups
open scoped BigOperators

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

local notation "η" => Matrix.map (minkowskiMatrix (d := 3)) ofRealHom
local notation "Λ(" s ")" => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s)
local notation "TensorMatrix" => Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ

variable {ι κ : Type*}
  {Z : (ι → TensorMatrix) →ₗ[ℂ] κ → TensorMatrix}

/-- Projecting the mixed operators onto their trace parts gives the same result as mixing
only the bare trace parts, for any linear mixing map intertwining the Lorentz action on
arbitrary input and output label types. -/
theorem tracePart_mix_eq
    (hZ : ∀ (s : SL(2, ℂ)) X j, Z (fun i => Λ(s) * X i * Λ(s)ᵀ) j =
      Λ(s) * Z X j * Λ(s)ᵀ)
    (X : ι → TensorMatrix) (j : κ) :
    tracePart η (Z X j) = Z (fun i => tracePart η (X i)) j := by
  classical
  let evalMix : (ι → TensorMatrix) →ₗ[ℂ] TensorMatrix := (LinearMap.proj j).comp Z
  have evalMix_apply (W : ι → TensorMatrix) : evalMix W = Z W j := by
    simp only [evalMix, LinearMap.comp_apply, LinearMap.proj_apply]
  have hblock (c : ι → ℂ) (Y : TensorMatrix) :
      tracePart η (Z (fun i => c i • Y) j) = Z (fun i => c i • tracePart η Y) j := by
    let block : Module.End ℂ TensorMatrix :=
      evalMix.comp (LinearMap.pi fun i => c i • LinearMap.id)
    have block_apply (W : TensorMatrix) : block W = Z (fun i => c i • W) j := by
      simp only [block, LinearMap.comp_apply, evalMix_apply]
      apply congrArg (fun U : ι → TensorMatrix => Z U j)
      funext i
      simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hblockEquiv (s : SL(2, ℂ)) (W : TensorMatrix) :
        block (Λ(s) * W * Λ(s)ᵀ) = Λ(s) * block W * Λ(s)ᵀ := by
      simpa only [block_apply, Matrix.mul_smul, Matrix.smul_mul] using hZ s (fun i => c i • W) j
    simpa only [block_apply] using tracePart_map_eq_of_lorentzEquivariant hblockEquiv Y
  let entry (a b : Fin 1 ⊕ Fin 3) : ι → TensorMatrix :=
    fun i => X i a b • Matrix.single a b 1
  have hX : (∑ a, ∑ b, entry a b) = X := by
    funext i
    simpa only [Finset.sum_apply, entry, Matrix.smul_single, smul_eq_mul, mul_one] using
      (Matrix.matrix_eq_sum_single (X i)).symm
  have tracePart_compLeft_apply (W : ι → TensorMatrix) :
      (tracePart η).compLeft ι W = fun i => tracePart η (W i) := by
    funext i
    rw [LinearMap.compLeft_apply, Function.comp_apply]
  have hentry (a b : Fin 1 ⊕ Fin 3) :
      tracePart η (evalMix (entry a b)) = evalMix ((tracePart η).compLeft ι (entry a b)) := by
    simpa only [evalMix_apply, tracePart_compLeft_apply, entry, map_smul]
      using hblock (fun i => X i a b) (Matrix.single a b 1)
  have htrace : tracePart η (evalMix X) = evalMix ((tracePart η).compLeft ι X) := by
    rw [← hX]
    simp only [map_sum, hentry]
  simpa only [evalMix_apply, tracePart_compLeft_apply] using htrace

/-- Projecting the mixed operators onto their traceless parts gives the same result as
mixing only the bare traceless parts. In particular a pure-trace input cannot generate a
traceless operator through Lorentz-covariant mixing. -/
theorem tracelessPart_mix_eq
    (hZ : ∀ (s : SL(2, ℂ)) X j, Z (fun i => Λ(s) * X i * Λ(s)ᵀ) j =
      Λ(s) * Z X j * Λ(s)ᵀ)
    (X : ι → TensorMatrix) (j : κ) :
    tracelessPart η (Z X j) = Z (fun i => tracelessPart η (X i)) j := by
  simp only [tracelessPart_apply, tracePart_mix_eq hZ]
  exact congrFun (Z.map_sub X (fun i => tracePart η (X i))).symm j

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
