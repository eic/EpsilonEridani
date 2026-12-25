/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Scalar restriction of the exterior derivative

Complex differential forms can be integrated on real contours by restricting
scalars. At a point where the form is differentiable over the larger field, exterior
differentiation commutes with restriction to the smaller field. In particular,
a form of degree at least the dimension of its domain remains closed after
scalar restriction at each point of differentiability over the larger field.
-/

public section

open ContinuousAlternatingMap

namespace EpsilonEridani

section RestrictScalars

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {𝕜' D E F ι : Type*}
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedSpace 𝕜' D] [IsScalarTower 𝕜 𝕜' D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {ω : D → E [⋀^ι]→L[𝕜'] F} {x : D}

/-- Restricting the scalars of a differentiable family of continuous alternating maps
gives a family differentiable over the smaller field. -/
theorem differentiableAt_continuousAlternatingMap_restrictScalars [Finite ι]
    (hω : DifferentiableAt 𝕜' ω x) :
    DifferentiableAt 𝕜 (fun y ↦ (ω y).restrictScalars 𝕜) x := by
  let := Fintype.ofFinite ι
  let L := (restrictScalarsLI (𝕜 := 𝕜') (E := E) (F := F) (ι := ι) 𝕜).toContinuousLinearMap
  exact L.differentiableAt.comp x (hω.restrictScalars 𝕜)

/-- Restricting the scalars of a continuously differentiable family of continuous
alternating maps preserves the order of differentiability over the smaller field. -/
theorem contDiffAt_continuousAlternatingMap_restrictScalars [Fintype ι] {r : WithTop ℕ∞}
    (hω : ContDiffAt 𝕜' r ω x) :
    ContDiffAt 𝕜 r (fun y ↦ (ω y).restrictScalars 𝕜) x := by
  let L := (restrictScalarsLI (𝕜 := 𝕜') (E := E) (F := F) (ι := ι) 𝕜).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp x (hω.restrict_scalars 𝕜)

end RestrictScalars

/-- At a point of differentiability over `𝕜'`, exterior differentiation commutes
with restriction of scalars to `𝕜`. -/
theorem extDeriv_restrictScalars (𝕜 : Type*) [NontriviallyNormedField 𝕜] {𝕜' E F : Type*}
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜'] F} {x : E} (hω : DifferentiableAt 𝕜' ω x) :
    extDeriv (fun y ↦ (ω y).restrictScalars 𝕜) x = (extDeriv ω x).restrictScalars 𝕜 := by
  ext v
  rw [coe_restrictScalars, extDeriv_apply
    (differentiableAt_continuousAlternatingMap_restrictScalars 𝕜 hω), extDeriv_apply hω]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_restrictScalars, ContinuousLinearMap.coe_restrictScalars',
    (hω.continuousAlternatingMap_apply_const (i.removeNth v)).fderiv_restrictScalars 𝕜]

/-- A form differentiable over `𝕜'` at `x` has zero exterior derivative after scalar
restriction to `𝕜` if its degree is at least the dimension over `𝕜'`. -/
theorem extDeriv_restrictScalars_eq_zero_of_finrank_le {𝕜 𝕜' E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    [FiniteDimensional 𝕜' E] {n : ℕ} {x : E}
    {η : E → E [⋀^Fin n]→L[𝕜'] F} (hdim : Module.finrank 𝕜' E ≤ n)
    (hη : DifferentiableAt 𝕜' η x) :
    extDeriv (fun y ↦ (η y).restrictScalars 𝕜) x = 0 := by
  have hzero : extDeriv η x = 0 :=
    eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hdim)
  rw [extDeriv_restrictScalars 𝕜 hη, hzero]
  ext v
  simp

end EpsilonEridani
