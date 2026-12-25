/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
public import EpsilonEridani.Mathematics.Topology.Algebra.Module.Equiv.AutomorphismGroup

/-!
# Differentiation under invertible continuous linear operators

Differentiation commutes with the action of a fixed unit, including when the operator
is linear over a larger scalar ring than the derivative uses. The inverse operator preserves
differentiability in the reverse direction, so the rule also holds for totalized derivatives
at points where the curve is not differentiable.
-/

public section

namespace EpsilonEridani

/-- Differentiation commutes with the action of a fixed unit. Invertibility
also preserves the cases where `deriv` returns zero for a nondifferentiable curve. -/
theorem Units.comp_deriv {𝕜 R F E : Type*} [NontriviallyNormedField 𝕜] [Semiring R]
    [Monoid F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module R E]
    [LinearMap.CompatibleSMul E E 𝕜 R]
    [FunLike F E E] [ContinuousLinearMapClass F R E E]
    [IsOneApplyEqSelf F] [IsMulApplyEqComp F] (u : Fˣ) (f : 𝕜 → E) (t : 𝕜) :
    deriv ((u : F) ∘ f) t = (u : F) (deriv f t) := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.restrictScalars_apply,
    Units.continuousLinearEquivOfClass_apply] using
    ((Units.continuousLinearEquivOfClass (R := R) u).restrictScalars 𝕜).comp_deriv f t

end EpsilonEridani
