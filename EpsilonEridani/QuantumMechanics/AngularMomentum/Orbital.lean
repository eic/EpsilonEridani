/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Orbital and total angular momentum of a wave function with internal degrees of freedom

A particle, or the relative motion of two particles, with internal (spin) degrees of freedom has
wave functions `ψ : ℝ³ → V` of the position `r`, with values in a complex normed space `V`. The
component along a real three-vector `b` of the orbital angular momentum `L = r × p`, with
`p = -i ∇` in units of `ħ`, is the first-order differential operator

`(L · b) ψ (r) = b · (r × (-i ∇ψ (r))) = -i (b × r) · ∇ψ (r)`,

the derivative of `ψ` along the velocity field `r ↦ b × r` of the rotations about `b`, TauCeti's
infinitesimal rotation `TauCeti.euclideanCrossProduct`
(`EpsilonEridani.QuantumMechanics.orbitalAngularMomentumAlong`). It is defined here pointwise,
for an arbitrary function, through the Fréchet derivative; its values carry meaning at points
where `ψ` is differentiable, elsewhere the derivative being zero by convention. If an angular
momentum representation `ρ` acts on `V` (a spin), the total angular momentum is
`J · b = L · b + S · b`, with `S · b = ρ.Jalong b` acting on the value of the wave function
(`EpsilonEridani.QuantumMechanics.totalAngularMomentumAlong`).

Physlib's `QuantumMechanics.angularMomentumCLM` is the orbital angular momentum, with `ħ`, on
complex-valued Schwartz functions; the operator here acts on vector-valued wave functions, and
on functions that are only differentiable at the point considered, such as the products of a
smooth function with the singular direction field `r / |r|` that appear in two-body
interactions.

The results are:

* `L · b` is `-i` times the derivative along the rotation orbit `t ↦ r + t (b × r)`
  (`orbitalAngularMomentumAlong_eq_of_hasDerivAt`); it vanishes at the origin, annihilates
  constants and is additive on differentiable functions;
* it obeys the Leibniz rule `L · b (g ψ) = g (L · b ψ) + (L · b g) ψ` for a scalar function `g`
  (`orbitalAngularMomentumAlong_smul`);
* it annihilates every radial function `r ↦ f (|r|)` (`orbitalAngularMomentumAlong_comp_norm`):
  the rotation field `b × r` is orthogonal to `r` (`TauCeti.inner_euclideanCrossProduct_self`), so
  `|r + t (b × r)|` is even in `t`;
* consequently multiplication by a differentiable radial function commutes with the total angular
  momentum (`totalAngularMomentumAlong_smul_comp_norm`).

## Main definitions

* `EpsilonEridani.QuantumMechanics.orbitalAngularMomentumAlong b ψ`: the wave function
  `(L · b) ψ`.
* `EpsilonEridani.QuantumMechanics.totalAngularMomentumAlong b ρ ψ`: the wave function
  `(J · b) ψ = (L · b) ψ + (S · b) ψ`, for the spin `S` given by `ρ`.

## References

* A. Messiah, *Quantum Mechanics*, vol. II, North-Holland (1962), Chapter XIII.
-/

public section

open Complex PhyslibAlpha.Sl2 TauCeti WithLp

namespace EpsilonEridani.QuantumMechanics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Orbital angular momentum -/

/-- The component `L · b` of the orbital angular momentum, in units of `ħ`, applied to a wave
function `ψ : ℝ³ → V`: `(L · b) ψ (r) = -i (b × r) · ∇ψ (r)`, the derivative of `ψ` at `r` along
the rotation field `b × r`, times `-i`. -/
noncomputable def orbitalAngularMomentumAlong (b : Fin 3 → ℝ) (ψ : ℝ³ → V) (x : ℝ³) : V :=
  -(I • fderiv ℝ ψ x (euclideanCrossProduct (toLp 2 b) x))

/-- The defining formula `(L · b) ψ (r) = -i Dψ(r) (b × r)`. -/
theorem orbitalAngularMomentumAlong_def (b : Fin 3 → ℝ) (ψ : ℝ³ → V) (x : ℝ³) :
    orbitalAngularMomentumAlong b ψ x =
      -(I • fderiv ℝ ψ x (euclideanCrossProduct (toLp 2 b) x)) :=
  (rfl)

/-- `L · b` is `-i` times the derivative along the rotation orbit `t ↦ r + t (b × r)`: if the
wave function is differentiable at `r` and its restriction to that line has derivative `v` at
`t = 0`, then `(L · b) ψ (r) = -i v`. -/
theorem orbitalAngularMomentumAlong_eq_of_hasDerivAt (b : Fin 3 → ℝ) {ψ : ℝ³ → V} {x : ℝ³}
    {v : V} (hψ : DifferentiableAt ℝ ψ x)
    (h : HasDerivAt (fun t : ℝ ↦ ψ (x + t • euclideanCrossProduct (toLp 2 b) x)) v 0) :
    orbitalAngularMomentumAlong b ψ x = -(I • v) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • euclideanCrossProduct (toLp 2 b) x)
      (euclideanCrossProduct (toLp 2 b) x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
  rw [orbitalAngularMomentumAlong_def,
    (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique h]

/-- The orbital angular momentum annihilates constant wave functions. -/
@[simp]
theorem orbitalAngularMomentumAlong_const (b : Fin 3 → ℝ) (v : V) :
    orbitalAngularMomentumAlong b (fun _ ↦ v) = 0 := by
  ext x
  simp [orbitalAngularMomentumAlong_def]

/-- The orbital angular momentum vanishes at the origin, where the rotation field `b × r` does. -/
@[simp]
theorem orbitalAngularMomentumAlong_apply_zero (b : Fin 3 → ℝ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong b ψ 0 = 0 := by
  simp [orbitalAngularMomentumAlong_def]

/-- The orbital angular momentum is additive on wave functions differentiable at the point. -/
theorem orbitalAngularMomentumAlong_add (b : Fin 3 → ℝ) {ψ φ : ℝ³ → V} {x : ℝ³}
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    orbitalAngularMomentumAlong b (ψ + φ) x =
      orbitalAngularMomentumAlong b ψ x + orbitalAngularMomentumAlong b φ x := by
  simp [orbitalAngularMomentumAlong_def, fderiv_add hψ hφ, smul_add, add_comm]

/-- The Leibniz rule for the orbital angular momentum and a scalar function `g`:
`L · b (g ψ) = g (L · b ψ) + (L · b g) ψ`. -/
theorem orbitalAngularMomentumAlong_smul (b : Fin 3 → ℝ) {g : ℝ³ → ℂ} {ψ : ℝ³ → V} {x : ℝ³}
    (hg : DifferentiableAt ℝ g x) (hψ : DifferentiableAt ℝ ψ x) :
    orbitalAngularMomentumAlong b (fun y ↦ g y • ψ y) x =
      g x • orbitalAngularMomentumAlong b ψ x + orbitalAngularMomentumAlong b g x • ψ x := by
  simp only [orbitalAngularMomentumAlong_def, fderiv_fun_smul hg hψ]
  simp [smul_add, smul_smul, mul_comm, neg_smul, add_comm]

/-- The orbital angular momentum annihilates every radial wave function `r ↦ f (|r|)`, whatever
the regularity of the profile `f`. -/
@[simp]
theorem orbitalAngularMomentumAlong_comp_norm (b : Fin 3 → ℝ) (f : ℝ → V) :
    orbitalAngularMomentumAlong b (fun y ↦ f ‖y‖) = 0 := by
  ext x
  by_cases hg : DifferentiableAt ℝ (fun y : ℝ³ ↦ f ‖y‖) x
  swap
  · simp [orbitalAngularMomentumAlong_def, fderiv_zero_of_not_differentiableAt hg]
  have hline (v : ℝ³) : HasDerivAt (fun t : ℝ ↦ f ‖x + t • v‖) (fderiv ℝ (fun y ↦ f ‖y‖) x v) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x) (by simp)
  obtain ⟨w, hw⟩ : ∃ w, w = euclideanCrossProduct (toLp 2 b) x := ⟨_, rfl⟩
  -- `|x - t w| = |x + t w|` because `w ⊥ x`, so the derivatives along `±w` agree.
  have heven : (fun t : ℝ ↦ f ‖x + t • -w‖) = fun t : ℝ ↦ f ‖x + t • w‖ := by
    funext t
    have hperp : inner ℝ (t • w) x = 0 := by
      rw [real_inner_smul_left, real_inner_comm, hw, inner_euclideanCrossProduct_self, mul_zero]
    rw [smul_neg, ← sub_eq_add_neg, norm_sub_eq_norm_add hperp]
  have h := (hline (-w)).unique (heven ▸ hline w)
  rw [map_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
  rw [orbitalAngularMomentumAlong_def, ← hw, h.resolve_left two_ne_zero, smul_zero, neg_zero,
    Pi.zero_apply]

/-! ### Total angular momentum -/

/-- The component `J · b = L · b + S · b` of the total angular momentum applied to a wave function
`ψ : ℝ³ → V`, where the spin `S` is the angular momentum representation `ρ` on `V`, acting on the
values of `ψ`. -/
noncomputable def totalAngularMomentumAlong (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    (ψ : ℝ³ → V) (x : ℝ³) : V :=
  orbitalAngularMomentumAlong b ψ x + ρ.Jalong b (ψ x)

/-- The defining formula `(J · b) ψ (r) = (L · b) ψ (r) + (S · b) (ψ (r))`. -/
theorem totalAngularMomentumAlong_def (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    (ψ : ℝ³ → V) (x : ℝ³) :
    totalAngularMomentumAlong b ρ ψ x = orbitalAngularMomentumAlong b ψ x + ρ.Jalong b (ψ x) :=
  (rfl)

/-- Multiplication by a radial function `r ↦ f (|r|)` commutes with the total angular momentum
at every point at which the radial function and the wave function are differentiable. -/
theorem totalAngularMomentumAlong_smul_comp_norm (b : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) {f : ℝ → ℂ} {ψ : ℝ³ → V} {x : ℝ³}
    (hf : DifferentiableAt ℝ (fun y ↦ f ‖y‖) x) (hψ : DifferentiableAt ℝ ψ x) :
    totalAngularMomentumAlong b ρ (fun y ↦ f ‖y‖ • ψ y) x =
      f ‖x‖ • totalAngularMomentumAlong b ρ ψ x := by
  simp [totalAngularMomentumAlong_def, orbitalAngularMomentumAlong_smul b hf hψ, smul_add]

end EpsilonEridani.QuantumMechanics
