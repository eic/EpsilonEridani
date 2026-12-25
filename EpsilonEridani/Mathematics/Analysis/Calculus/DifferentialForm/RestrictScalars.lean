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
the `𝕜`-restricted pullback of an `n`-form on a space of dimension at most `n`
over `𝕜'` has vanishing exterior derivative where the form is differentiable
over `𝕜'` at the image point and the pullback map has regularity at least
`minSmoothness 𝕜 2` (`C²` over `ℝ` or `ℂ`).
-/

public section

open ContinuousAlternatingMap

namespace EpsilonEridani

section RestrictScalars

variable {𝕜 𝕜' D E F ι : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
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
theorem extDeriv_restrictScalars {𝕜 𝕜' E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜'] F} {x : E} (hω : DifferentiableAt 𝕜' ω x) :
    extDeriv (fun y ↦ (ω y).restrictScalars 𝕜) x = (extDeriv ω x).restrictScalars 𝕜 := by
  ext v
  rw [coe_restrictScalars, extDeriv_apply (differentiableAt_continuousAlternatingMap_restrictScalars
    (𝕜 := 𝕜) hω), extDeriv_apply hω]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_restrictScalars, ContinuousLinearMap.coe_restrictScalars',
    (hω.continuousAlternatingMap_apply_const (i.removeNth v)).fderiv_restrictScalars 𝕜]

/-- The pullback of an `n`-form after scalar restriction to `𝕜` has zero exterior
derivative at `x` if the form is differentiable over `𝕜'` at `H x`, the target has
dimension at most `n` over `𝕜'`, and `H` has regularity at least `minSmoothness 𝕜 2`
at `x`. -/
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
  have hω := differentiableAt_continuousAlternatingMap_restrictScalars (𝕜 := 𝕜) hη
  have hzero : extDeriv η (H x) = 0 :=
    eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hdim)
  rw [extDeriv_pullback hω hH hr, extDeriv_restrictScalars hη, hzero]
  ext v
  simp

end EpsilonEridani
