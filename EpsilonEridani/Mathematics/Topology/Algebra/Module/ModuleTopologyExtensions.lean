/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The canonical topology of a finite-dimensional real vector space

A finite-dimensional real vector space with its canonical topology `IsModuleTopology ℝ E` is
Hausdorff, second countable and σ-compact, being linearly homeomorphic to a finite power of `ℝ`.
-/

public section

namespace IsModuleTopology

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsModuleTopology ℝ E]
  [Module.Finite ℝ E]

/-- A finite-dimensional real vector space with its canonical topology is Hausdorff. -/
theorem t2Space_of_finite_real : T2Space E :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquivOfIsModuleTopology.symm.toHomeomorph.t2Space

/-- A finite-dimensional real vector space with its canonical topology is second countable. -/
theorem secondCountableTopology_of_finite_real : SecondCountableTopology E :=
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquivOfIsModuleTopology
  e.toHomeomorph.secondCountableTopology

/-- A finite-dimensional real vector space with its canonical topology is σ-compact. -/
theorem sigmaCompactSpace_of_finite_real : SigmaCompactSpace E :=
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquivOfIsModuleTopology
  e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace

end IsModuleTopology
