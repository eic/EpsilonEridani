/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
public import EpsilonEridani.Mathematics.Topology.Algebra.Module.Equiv.AutomorphismGroup

/-!
# Differentiation under a continuous linear group action

Differentiation commutes with the action of a fixed group element, including when the action
is linear over a larger scalar ring than the derivative uses. The inverse action preserves
differentiability in the reverse direction, so the rule also holds for totalized derivatives
at points where the curve is not differentiable.
-/

public section

namespace EpsilonEridani

/-- Differentiation commutes with the action of a fixed group element. Invertibility
also preserves the cases where `deriv` returns zero for a nondifferentiable curve. -/
theorem deriv_monoidHom_apply {𝕜 R G F E Hom : Type*} [NontriviallyNormedField 𝕜] [Semiring R]
    [Group G] [Monoid F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module R E]
    [LinearMap.CompatibleSMul E E 𝕜 R]
    [FunLike F E E] [ContinuousLinearMapClass F R E E]
    [IsOneApplyEqSelf F] [IsMulApplyEqComp F]
    [FunLike Hom G F] [MonoidHomClass Hom G F] (ρ : Hom) (g : G) (f : 𝕜 → E) (t : 𝕜) :
    deriv (fun s => ρ g (f s)) t = ρ g (deriv f t) := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.restrictScalars_apply,
    continuousLinearEquivOfMonoidHom_apply] using
    ((continuousLinearEquivOfMonoidHom (R := R) ρ g).restrictScalars 𝕜).comp_deriv f t

end EpsilonEridani
