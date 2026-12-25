/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Scalar restriction of the exterior derivative

Complex differential forms can be integrated on real contours by restricting
scalars. Exterior differentiation commutes with this restriction.
-/

public section

open ContinuousAlternatingMap

namespace EpsilonEridani

/-- The exterior derivative of a differentiable form commutes with scalar restriction. -/
theorem extDeriv_restrictScalars {𝕜 𝕜' E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜'] F} {x : E} (hω : DifferentiableAt 𝕜' ω x) :
    extDeriv (fun y ↦ (ω y).restrictScalars 𝕜) x = (extDeriv ω x).restrictScalars 𝕜 := by
  let L := (restrictScalarsLI (𝕜 := 𝕜') (E := E) (F := F) (ι := Fin n) 𝕜).toContinuousLinearMap
  have hL : DifferentiableAt 𝕜 (fun y ↦ (ω y).restrictScalars 𝕜) x :=
    L.differentiableAt.comp x (hω.restrictScalars 𝕜)
  ext v
  rw [coe_restrictScalars, extDeriv_apply hL, extDeriv_apply hω]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_restrictScalars,
    (hω.continuousAlternatingMap_apply_const (i.removeNth v)).fderiv_restrictScalars 𝕜]
  rfl

end EpsilonEridani
