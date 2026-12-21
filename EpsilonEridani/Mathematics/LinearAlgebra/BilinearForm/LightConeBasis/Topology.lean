/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Topology of light-cone decompositions

The transverse square of a light-cone decomposition is continuous in a finite-dimensional
Hausdorff topological vector space over a complete nontrivially normed field.
This continuity supports the study of regions defined by bounds on the transverse square,
including their closedness and, under additional hypotheses, their compactness.
-/

public section

namespace LinearMap.BilinForm.LightConeBasis

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  {B : LinearMap.BilinForm 𝕜 E} (L : LightConeBasis B)

/-- Continuity of the transverse square in a finite-dimensional light-cone decomposition. -/
theorem continuous_bilinForm_transverseProj_self :
    Continuous (fun v => B (L.transverseProj v) (L.transverseProj v)) := by
  have : IsModuleTopology 𝕜 E := isModuleTopologyOfFiniteDimensional
  have ht := L.transverseProj.continuous_of_finiteDimensional
  exact (IsModuleTopology.continuous_bilinear_of_finite_left B).comp (ht.prodMk ht)

end LinearMap.BilinForm.LightConeBasis
