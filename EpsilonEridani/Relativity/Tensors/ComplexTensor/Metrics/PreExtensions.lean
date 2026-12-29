/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import PhyslibAlpha.Relativity.Tensors.ComplexTensor.Metrics.Pre

/-!
# Lorentz-invariant matrices

PhyslibAlpha's `Lorentz.ComplexVector.invariants_tprod_eq_span_metricVal` identifies the
invariant line of the tensor product of two complex Lorentz vectors. We express that
characterization directly on matrices of contravariant components.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

local notation "η" => Matrix.map (minkowskiMatrix (d := 3)) ofRealHom
local notation "Λ(" s ")" => LorentzGroup.toComplex (Lorentz.SL2C.toLorentzGroup s)

/-- A complex matrix of two contravariant Lorentz indices in four dimensions is fixed by
every transformation from `SL(2, ℂ)` exactly when it is a scalar multiple of the
complexified Minkowski metric. -/
theorem lorentzInvariant_iff_exists_eq_smul_metric
    {X : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ} :
    (∀ s : SL(2, ℂ), Λ(s) * X * Λ(s)ᵀ = X) ↔ ∃ c : ℂ, X = c • η := by
  constructor
  · intro hX
    obtain ⟨c, hc⟩ := Representation.exists_eq_smul_of_invariants_eq_span
      Lorentz.ComplexVector.invariants_tprod_eq_span_metricVal
      (x := Lorentz.contrContrToMatrix.symm X) fun s => by
        simp only [Representation.tprod_apply, Lorentz.contrContrToMatrix_ρ_symm, hX]
    refine ⟨c, Lorentz.contrContrToMatrix.symm.injective ?_⟩
    simpa only [map_smul, Lorentz.ComplexVector.metricVal] using hc
  · rintro ⟨c, rfl⟩ s
    rw [Matrix.mul_smul, Matrix.smul_mul, LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose]

end EpsilonEridani
