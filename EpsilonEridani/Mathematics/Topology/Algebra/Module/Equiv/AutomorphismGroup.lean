/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Continuous linear equivalences from group actions

A monoid homomorphism from a group to continuous linear endomorphisms acts by continuous
linear equivalences. The inverse equivalence acts by the inverse group element.
-/

public section

namespace EpsilonEridani

variable {R F E : Type*} [Semiring R]
  [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [FunLike F E E] [ContinuousLinearMapClass F R E E]

private theorem continuous_ofClass (φ : F) : Continuous ⇑(LinearMap.ofClass φ : E →ₗ[R] E) := by
  simpa only [LinearMap.coe_ofClass] using map_continuous φ

variable {G Hom : Type*} [Group G] [Monoid F]
  [IsOneApplyEqSelf F] [IsMulApplyEqComp F]
  [FunLike Hom G F] [MonoidHomClass Hom G F] (ρ : Hom)

/-- A fixed group element acts by a continuous linear equivalence, with inverse given by
the action of the inverse group element. The action may be any `MonoidHomClass` member. -/
def continuousLinearEquivOfMonoidHom (g : G) : E ≃L[R] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ⟨LinearMap.ofClass (ρ g), continuous_ofClass (ρ g)⟩
    ⟨LinearMap.ofClass (ρ g⁻¹), continuous_ofClass (ρ g⁻¹)⟩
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
theorem continuousLinearEquivOfMonoidHom_apply (g : G) (z : E) :
    continuousLinearEquivOfMonoidHom (R := R) ρ g z = ρ g z := by
  simp only [continuousLinearEquivOfMonoidHom, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    ContinuousLinearMap.coe_mk', LinearMap.coe_ofClass]

/-- The inverse continuous linear equivalence applies the inverse group element. -/
@[simp]
theorem continuousLinearEquivOfMonoidHom_symm_apply (g : G) (z : E) :
    (continuousLinearEquivOfMonoidHom (R := R) ρ g).symm z = ρ g⁻¹ z := by
  simp only [continuousLinearEquivOfMonoidHom, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_mk',
    LinearMap.coe_ofClass]

end EpsilonEridani
