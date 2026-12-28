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
the spacetime indices. It follows from the trace projection theorem applied to each
input-output block of the mixing map.

## References

* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

local notation "η" => Matrix.map (minkowskiMatrix (d := 3)) ofRealHom
local notation "Λ(" s ")" => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s)
local notation "TensorMatrix" => Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ

variable {ι κ : Type*} [Finite ι]
  {Z : (ι → TensorMatrix) →ₗ[ℂ] κ → TensorMatrix}

/-- Projecting the mixed operators onto their trace parts gives the same result as mixing
only the bare trace parts, for any linear mixing map intertwining the Lorentz action. -/
theorem tracePart_mix_eq
    (hZ : ∀ (s : SL(2, ℂ)) X j, Z (fun i => Λ(s) * X i * Λ(s)ᵀ) j =
      Λ(s) * Z X j * Λ(s)ᵀ)
    (X : ι → TensorMatrix) (j : κ) :
    tracePart η (Z X j) = Z (fun i => tracePart η (X i)) j := by
  classical
  let evalMix : (ι → TensorMatrix) →ₗ[ℂ] TensorMatrix := (LinearMap.proj j).comp Z
  have h : (tracePart η).comp evalMix = evalMix.comp ((tracePart η).compLeft ι) := by
    apply LinearMap.pi_ext
    intro i Y
    let block : Module.End ℂ TensorMatrix :=
      evalMix.comp (LinearMap.single ℂ (fun _ : ι => TensorMatrix) i)
    have hblock (s : SL(2, ℂ)) (W : TensorMatrix) :
        block (Λ(s) * W * Λ(s)ᵀ) = Λ(s) * block W * Λ(s)ᵀ := by
      have hsingle : (fun k => Λ(s) * (Pi.single i W : ι → TensorMatrix) k * Λ(s)ᵀ) =
          Pi.single i (Λ(s) * W * Λ(s)ᵀ) := by
        funext k
        simpa only [LinearMap.mulLeftRight_apply] using
          LinearMap.apply_single (fun _ : ι => LinearMap.mulLeftRight ℂ (Λ(s), Λ(s)ᵀ)) i k W
      simpa only [block, evalMix, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply, hsingle] using hZ s (Pi.single i W) j
    have hsingle : (tracePart η).compLeft ι (Pi.single i Y) = Pi.single i (tracePart η Y) :=
      funext fun k => LinearMap.apply_single (fun _ : ι => tracePart η) i k Y
    simpa only [block, LinearMap.comp_apply, LinearMap.single_apply, hsingle] using
      tracePart_map_eq_of_lorentzEquivariant block hblock Y
  exact LinearMap.congr_fun h X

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
