/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Scalar restriction of the exterior derivative

Complex differential forms can be integrated on real contours by restricting
scalars. At a point where the form is differentiable over the larger field, exterior
differentiation commutes with restriction to the smaller field. In particular,
the pullback of a top-degree form has vanishing exterior derivative at points where
the form is differentiable and the pullback map is sufficiently smooth.
-/

public section

open ContinuousAlternatingMap

namespace EpsilonEridani

/-- At a point of differentiability over `𝕜'`, exterior differentiation commutes
with restriction of scalars to `𝕜`. -/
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
  simp only [coe_restrictScalars, ContinuousLinearMap.coe_restrictScalars',
    (hω.continuousAlternatingMap_apply_const (i.removeNth v)).fderiv_restrictScalars 𝕜]

/-- The pullback of an `n`-form after scalar restriction to `𝕜` has zero exterior
derivative at `x` if the form is differentiable over `𝕜'` at `H x`, the target has
dimension at most `n` over `𝕜'`, and `H` is sufficiently smooth at `x`. -/
theorem extDeriv_pullback_restrictScalars_eq_zero_of_finrank_le {𝕜 𝕜' D E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    [FiniteDimensional 𝕜' E] {n : ℕ} {r : WithTop ℕ∞} {H : D → E} {x : D}
    {η : E → E [⋀^Fin n]→L[𝕜'] F} (hdim : Module.finrank 𝕜' E ≤ n)
    (hη : DifferentiableAt 𝕜' η (H x)) (hH : ContDiffAt 𝕜 r H x)
    (hr : minSmoothness 𝕜 2 ≤ r) :
    extDeriv (fun y ↦ ((η (H y)).restrictScalars 𝕜).compContinuousLinearMap (fderiv 𝕜 H y)) x =
      0 := by
  let L := (restrictScalarsLI (𝕜 := 𝕜') (E := E) (F := F) (ι := Fin n) 𝕜).toContinuousLinearMap
  have hω : DifferentiableAt 𝕜 (fun z ↦ (η z).restrictScalars 𝕜) (H x) :=
    L.differentiableAt.comp (H x) (hη.restrictScalars 𝕜)
  have hzero : extDeriv η (H x) = 0 :=
    eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hdim)
  rw [extDeriv_pullback hω hH hr, extDeriv_restrictScalars hη, hzero]
  ext v
  simp

end EpsilonEridani
