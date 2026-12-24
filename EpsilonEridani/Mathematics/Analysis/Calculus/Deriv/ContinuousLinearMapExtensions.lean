/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
public import Mathlib.Algebra.Group.IsApply

/-!
# Differentiation under a continuous linear group action

A monoid homomorphism from a group to continuous linear endomorphisms acts by equivalences.
Differentiation commutes with the action of a fixed group element, including when the action
is linear over a larger scalar ring than the derivative uses.

The inverse action preserves differentiability in the reverse direction, so the rule also
holds for totalized derivatives at points where the curve is not differentiable. In the
gauge-covariance proof for straight links, this allows the gauge action at the evaluation
point to pass through the derivative of the transported field.
-/

public section

namespace EpsilonEridani

section GroupAction

variable {R G F E : Type*} [Semiring R] [Group G] [Monoid F]
  [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [FunLike F E E] [ContinuousLinearMapClass F R E E]
  [IsOneApplyEqSelf F] [IsMulApplyEqComp F] (ρ : G →* F)

/-- A fixed group element acts by a continuous linear equivalence, with inverse given by
the action of the inverse group element. -/
def groupActionContinuousLinearEquiv (g : G) : E ≃L[R] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ⟨LinearMap.ofClass (ρ g), show Continuous ⇑(LinearMap.ofClass (ρ g) : E →ₗ[R] E) by
      rw [LinearMap.coe_ofClass]
      exact map_continuous (ρ g)⟩
    ⟨LinearMap.ofClass (ρ g⁻¹), show Continuous ⇑(LinearMap.ofClass (ρ g⁻¹) : E →ₗ[R] E) by
      rw [LinearMap.coe_ofClass]
      exact map_continuous (ρ g⁻¹)⟩
    (by
      ext z : 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_ofClass, ContinuousLinearMap.id_apply]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
    (by
      ext z : 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_ofClass, ContinuousLinearMap.id_apply]
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])

/-- The continuous linear equivalence applies the original group action. -/
@[simp]
theorem groupActionContinuousLinearEquiv_apply (g : G) (z : E) :
    groupActionContinuousLinearEquiv (R := R) ρ g z = ρ g z := by
  simp only [groupActionContinuousLinearEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    ContinuousLinearMap.coe_mk', LinearMap.coe_ofClass]

/-- The inverse continuous linear equivalence applies the inverse group element. -/
@[simp]
theorem groupActionContinuousLinearEquiv_symm_apply (g : G) (z : E) :
    (groupActionContinuousLinearEquiv (R := R) ρ g).symm z = ρ g⁻¹ z := by
  simp only [groupActionContinuousLinearEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_mk',
    LinearMap.coe_ofClass]

end GroupAction

/-- Differentiation commutes with the action of a fixed group element. Invertibility
also preserves the cases where `deriv` returns zero for a nondifferentiable curve. -/
theorem deriv_groupAction {𝕜 R G F E : Type*} [NontriviallyNormedField 𝕜] [Semiring R]
    [Group G] [Monoid F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module R E]
    [LinearMap.CompatibleSMul E E 𝕜 R]
    [FunLike F E E] [ContinuousLinearMapClass F R E E]
    [IsOneApplyEqSelf F] [IsMulApplyEqComp F] (ρ : G →* F) (g : G) (f : 𝕜 → E) (t : 𝕜) :
    deriv (fun s => ρ g (f s)) t = ρ g (deriv f t) := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.restrictScalars_apply,
    groupActionContinuousLinearEquiv_apply] using
    ((groupActionContinuousLinearEquiv (R := R) ρ g).restrictScalars 𝕜).comp_deriv f t

end EpsilonEridani
