/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Continuous linear equivalences from units

A monoid of continuous linear operators acts by a monoid homomorphism into continuous linear
endomorphisms. A unit acts by a continuous linear equivalence whose inverse acts by the
inverse unit.
-/

public section

namespace EpsilonEridani

/-- Bundling an operator from a continuous linear map class as a linear map preserves continuity. -/
theorem continuous_linearMap_ofClass {R F E E' : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid E'] [Module R E'] [TopologicalSpace E']
    [FunLike F E E'] [ContinuousLinearMapClass F R E E'] (φ : F) :
    Continuous ⇑(LinearMap.ofClass φ : E →ₗ[R] E') := by
  simpa only [LinearMap.coe_ofClass] using map_continuous φ

variable {R F E : Type*} [Semiring R]
  [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [FunLike F E E] [ContinuousLinearMapClass F R E E]
  [Monoid F] [IsOneApplyEqSelf F] [IsMulApplyEqComp F]

/-- Bundle a monoid of continuous linear operators as continuous linear endomorphisms. -/
def continuousLinearMapOfClassMonoidHom : F →* (E →L[R] E) where
  toFun φ := ⟨LinearMap.ofClass φ, continuous_linearMap_ofClass φ⟩
  map_one' := by
    ext z : 1
    simp [ContinuousLinearMap.coe_mk', one_apply_eq_self]
  map_mul' φ ψ := by
    ext z : 1
    simp [ContinuousLinearMap.coe_mk', mul_apply_eq_comp]

/-- The bundled continuous linear endomorphism acts by the original operator. -/
@[simp]
theorem continuousLinearMapOfClassMonoidHom_apply (φ : F) (z : E) :
    continuousLinearMapOfClassMonoidHom (R := R) φ z = φ z := (rfl)

/-- A unit in a monoid of continuous linear operators acts by a continuous linear equivalence. -/
def Units.continuousLinearEquivOfClass (u : Fˣ) : E ≃L[R] E :=
  ContinuousLinearEquiv.ofUnit (Units.map continuousLinearMapOfClassMonoidHom u)

/-- The continuous linear equivalence applies the underlying operator of the unit. -/
@[simp]
theorem Units.continuousLinearEquivOfClass_apply (u : Fˣ) (z : E) :
    Units.continuousLinearEquivOfClass (R := R) u z = (u : F) z := (rfl)

/-- The inverse equivalence applies the underlying operator of the inverse unit. -/
@[simp]
theorem Units.continuousLinearEquivOfClass_symm_apply (u : Fˣ) (z : E) :
    (Units.continuousLinearEquivOfClass (R := R) u).symm z = (↑u⁻¹ : F) z := (rfl)

end EpsilonEridani
