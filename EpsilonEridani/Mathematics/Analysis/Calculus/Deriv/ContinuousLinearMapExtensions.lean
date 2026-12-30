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
theorem deriv_unit_comp {𝕜 R F E : Type*} [NontriviallyNormedField 𝕜] [Semiring R]
    [Monoid F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module R E]
    [LinearMap.CompatibleSMul E E 𝕜 R]
    [FunLike F E E] [ContinuousLinearMapClass F R E E]
    [IsOneApplyEqSelf F] [IsMulApplyEqComp F] (u : Fˣ) (f : 𝕜 → E) (t : 𝕜) :
    deriv ((u : F) ∘ f) t = (u : F) (deriv f t) := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.restrictScalars_apply,
    continuousLinearEquivOfUnit_apply] using
    ((continuousLinearEquivOfUnit (R := R) u).restrictScalars 𝕜).comp_deriv f t

/-- Differentiation commutes with the action of a fixed group element represented by
continuous linear operators. -/
theorem deriv_monoidHom_apply_comp {𝕜 R G F E : Type*} [NontriviallyNormedField 𝕜]
    [Semiring R] [Group G] [Monoid F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module R E]
    [LinearMap.CompatibleSMul E E 𝕜 R] [FunLike F E E] [ContinuousLinearMapClass F R E E]
    [IsOneApplyEqSelf F] [IsMulApplyEqComp F] (ρ : G →* F) (g : G) (f : 𝕜 → E) (t : 𝕜) :
    deriv (fun s => ρ g (f s)) t = ρ g (deriv f t) := by
  simpa only [MonoidHom.coe_toHomUnits, Function.comp_def] using
    deriv_unit_comp (𝕜 := 𝕜) (R := R) (ρ.toHomUnits g) f t

end EpsilonEridani
