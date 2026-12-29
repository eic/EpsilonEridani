/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import PhyslibAlpha.Relativity.Tensors.ComplexTensor.Metrics.Pre

/-!
# Trace projections of Lorentz-equivariant maps

On complex rank-two Lorentz tensors in four dimensions, every linear map intertwining the
action on two contravariant indices preserves the metric line and the traceless subspace.
PhyslibAlpha's `Lorentz.ComplexVector.invariants_tprod_eq_span_metricVal` identifies the
metric line, and `Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant` gives the
factorization of invariant linear maps through the trace.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

local notation "η" => Matrix.map (minkowskiMatrix (d := 3)) ofRealHom
local notation "Λ(" s ")" => LorentzGroup.toComplex (_root_.Lorentz.SL2C.toLorentzGroup s)

private theorem tracePart_metric : tracePart η η = η :=
  tracePart_self (det_ne_zero_of_left_inverse LorentzGroup.minkowskiMatrix_map_mul_self)
    (by norm_num)

private theorem tracePart_lorentzTransform (s : SL(2, ℂ))
    (X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracePart η (Λ(s) * X * Λ(s)ᵀ) = tracePart η X := by
  have hη : Λ(s) * η * Λ(s)ᵀ = η :=
    LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose _
  simpa only [transpose_transpose] using Matrix.tracePart_transpose_mul_mul
    (Λ := Λ(s)ᵀ) (g := η) (by rwa [transpose_transpose]) X

private theorem exists_eq_smul_metric_of_lorentzInvariant
    {X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ}
    (hX : ∀ s : SL(2, ℂ), Λ(s) * X * Λ(s)ᵀ = X) :
    ∃ c : ℂ, X = c • η := by
  have hmem : _root_.Lorentz.contrContrToMatrix.symm X ∈
      (_root_.Lorentz.ComplexVector.SL2CRep.tprod
        _root_.Lorentz.ComplexVector.SL2CRep).invariants := by
    intro s
    simp only [Representation.tprod_apply, _root_.Lorentz.contrContrToMatrix_ρ_symm, hX]
  rw [_root_.Lorentz.ComplexVector.invariants_tprod_eq_span_metricVal,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, _root_.Lorentz.contrContrToMatrix.symm.injective ?_⟩
  simpa only [map_smul, _root_.Lorentz.ComplexVector.metricVal] using hc.symm

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Every Lorentz-invariant linear map out of complex rank-two tensors factors through the
metric trace. The factor is its value on the metric divided by the spacetime dimension. -/
theorem LinearMap.map_eq_map_tracePart_of_lorentzInvariant
    (f : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ →ₗ[ℂ] V)
    (hf : ∀ (s : SL(2, ℂ)) X, f (Λ(s) * X * Λ(s)ᵀ) = f X)
    (X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    f X = f (tracePart η X) := by
  -- Subtract the map through the trace projection so that the residual kills the metric.
  let G := f - f.comp (tracePart η)
  have hG : ∀ (s : SL(2, ℂ)) Y, G (Λ(s) * Y * Λ(s)ᵀ) = G Y := by
    intro s Y
    simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, hf, tracePart_lorentzTransform]
  have hGη : G η = 0 := by
    simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, tracePart_metric, sub_self]
  obtain ⟨c, hc⟩ := _root_.Lorentz.map_eq_smul_map_minkowskiMatrix_of_invariant
    (F := G) (ρ := Representation.trivial ℂ SL(2, ℂ) V) (fun s Y => by simpa using hG s Y)
    (X := X) (fun _ => by simp)
  rw [hGη, smul_zero] at hc
  exact sub_eq_zero.mp hc

/-- A Lorentz-equivariant linear map of complex rank-two tensors commutes with the trace
projection. The action is the pushforward on the two contravariant indices. -/
theorem Module.End.tracePart_map_eq_of_lorentzEquivariant
    (R : Module.End ℂ (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ))
    (hR : ∀ (s : SL(2, ℂ)) X, R (Λ(s) * X * Λ(s)ᵀ) = Λ(s) * R X * Λ(s)ᵀ)
    (X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
    tracePart η (R X) = R (tracePart η X) := by
  have hRη (s : SL(2, ℂ)) : Λ(s) * R η * Λ(s)ᵀ = R η := by
    rw [← hR, LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose]
  obtain ⟨c, hc⟩ := exists_eq_smul_metric_of_lorentzInvariant hRη
  -- The trace of the output is invariant, so it only sees the trace of the input.
  let f := (tracePart η).comp R
  have hf (s : SL(2, ℂ)) (Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ) :
      f (Λ(s) * Y * Λ(s)ᵀ) = f Y := by
    simp only [f, LinearMap.comp_apply, hR, tracePart_lorentzTransform]
  have hproj := LinearMap.map_eq_map_tracePart_of_lorentzInvariant f hf X
  simp only [f, LinearMap.comp_apply] at hproj
  rw [hproj]
  have hfixed : tracePart η (R η) = R η := by rw [hc, map_smul, tracePart_metric]
  rw [tracePart_apply η X, map_smul, map_smul, hfixed]

end EpsilonEridani
