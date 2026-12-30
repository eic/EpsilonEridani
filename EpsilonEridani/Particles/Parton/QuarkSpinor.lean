/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Relativity.Fermions.Dirac.Basic

/-!
# Colour-valued Dirac spinors

A colour-valued spinor is presented by its evaluations on dual Dirac spinors.
Dirac endomorphisms act on the spin factor by precomposition with the dual map.
-/

public section

namespace EpsilonEridani.Particles.Parton

open Fermion

/-- A Dirac spinor with colour space `C`, presented by its colour-valued spin components.
Testing against `ℓ : Dirac*` extracts a colour vector, so a spin endomorphism `A` acts by
precomposition of the test with `A`. This is the linear-map model of `Dirac ⊗ C`. -/
abbrev QuarkSpinor (C : Type*) [AddCommGroup C] [Module ℂ C] :=
  Module.Dual ℂ Dirac →ₗ[ℂ] C

namespace QuarkSpinor

variable {C : Type*} [AddCommGroup C] [Module ℂ C]

/-- The action of Dirac endomorphisms on the spin factor of a coloured spinor.
The test functional transforms by the dual map. -/
def endLift : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ (QuarkSpinor C) :=
  -- Evaluating the flipped composition on ψ and ℓ gives ψ (ℓ ∘ₗ A) definitionally.
  -- Both laws are reflexive since multiplication in Module.End is composition.
  AlgHom.ofLinearMap
    ((LinearMap.llcomp ℂ (Module.Dual ℂ Dirac) (Module.Dual ℂ Dirac) C).flip.comp
      Module.Dual.transpose) rfl (fun _ _ => rfl)

@[simp]
theorem endLift_apply (A : Module.End ℂ Dirac) (ψ : QuarkSpinor C) (ℓ : Module.Dual ℂ Dirac) :
    endLift A ψ ℓ = ψ (ℓ ∘ₗ A) := (rfl)

/-- Successive spin actions combine in matrix product order. Use this explicitly, as
`map_mul` and `mul_apply_eq_comp` simplify the right-hand side back to the left. -/
theorem endLift_endLift (A B : Module.End ℂ Dirac) (ψ : QuarkSpinor C) :
    endLift A (endLift B ψ) = endLift (A * B) ψ := by
  rw [map_mul, mul_apply_eq_comp]

/-- The spin action of an involution undoes itself: acting twice with `A`, where `A * A = 1`,
gives back the spinor. -/
theorem endLift_endLift_of_mul_self_eq_one {A : Module.End ℂ Dirac} (h : A * A = 1)
    (ψ : QuarkSpinor C) : endLift A (endLift A ψ) = ψ := by
  rw [endLift_endLift, h, map_one, one_apply_eq_self]

/-- The spin action of an involution undoes itself on a linear map into spinors: composing twice
with the action of `A`, where `A * A = 1`, gives back the map. -/
theorem endLift_comp_endLift_comp_of_mul_self_eq_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A : Module.End ℂ Dirac} (h : A * A = 1) (φ : M →ₗ[ℂ] QuarkSpinor C) :
    (endLift A).comp ((endLift A).comp φ) = φ :=
  LinearMap.ext fun w => endLift_endLift_of_mul_self_eq_one h (φ w)

end QuarkSpinor

end EpsilonEridani.Particles.Parton
