/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Orbital and total angular momentum of a wave function with internal degrees of freedom

A particle, or the relative motion of two particles, with internal (spin) degrees of freedom has
wave functions `ψ : ℝ³ → V` of the position `r`, with values in a complex normed space `V`. The
component along a real three-vector `b` of the orbital angular momentum `L = r × p`, with
`p = -i ∇` in units of `ℏ`, is the first-order differential operator

`(L · b) ψ (r) = b · (r × (-i ∇ψ (r))) = -i (b × r) · ∇ψ (r)`,

the derivative of `ψ` along the velocity field `r ↦ b × r` of the rotations about `b`, TauCeti's
infinitesimal rotation `TauCeti.euclideanCrossProduct`
(`EpsilonEridani.QuantumMechanics.orbitalAngularMomentumAlong`). It is defined here pointwise,
for an arbitrary function, through the Fréchet derivative; its values carry meaning at points
where `ψ` is differentiable, elsewhere the derivative being zero by convention. If an angular
momentum representation `ρ` acts on `V` (a spin), the total angular momentum is
`J · b = L · b + S · b`, with `S · b = ρ.Jalong b` acting on the value of the wave function
(`EpsilonEridani.QuantumMechanics.totalAngularMomentumAlong`).

Physlib's `QuantumMechanics.angularMomentumCLM` is the orbital angular momentum, with `ℏ`, on
complex-valued Schwartz functions; the operator here acts on vector-valued wave functions, and
on functions that are only differentiable at the point considered, such as the products of a
smooth function with the singular direction field `r / |r|` that appear in two-body
interactions.

The results are:

* `L · b` is `-i` times the derivative along the rotation orbit `t ↦ r + t (b × r)`
  (`orbitalAngularMomentumAlong_eq_of_hasDerivAt`); it vanishes at the origin, annihilates
  constants and is additive on differentiable functions;
* it commutes with negation and with constant complex scalars, and is subtractive on
  differentiable functions;
* like `ρ.Jalong b`, it is real-linear in the axis `b`, with no regularity assumption
  (`orbitalAngularMomentumAlong_add_left`, `orbitalAngularMomentumAlong_smul_left`), and so is the
  total angular momentum;
* it obeys the Leibniz rule `L · b (g ψ) = g (L · b ψ) + (L · b g) ψ` for a scalar function `g`
  (`orbitalAngularMomentumAlong_smul`, `orbitalAngularMomentumAlong_fun_smul`), and
  `L · b (A ψ) = A (L · b ψ) + (L · b A) ψ` for an operator-valued function `A`
  (`orbitalAngularMomentumAlong_clm_apply`);
* it annihilates every radial function `r ↦ f (|r|)` (`orbitalAngularMomentumAlong_comp_norm`):
  the rotation field `b × r` is orthogonal to `r` (`TauCeti.inner_euclideanCrossProduct_self`), so
  `|r + t (b × r)|` is even in `t`;
* an operator field `A` whose orbital angular momentum is the commutator `[A, S · b]` with the spin
  commutes with the total angular momentum (`totalAngularMomentumAlong_clm_apply`);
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

/-- The component `L · b` of the orbital angular momentum, in units of `ℏ`, applied to a wave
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
  rw [orbitalAngularMomentumAlong_def,
    (HasFDerivAt.hasLineDerivAt hψ.hasFDerivAt (euclideanCrossProduct (toLp 2 b) x)).unique h]

/-- The orbital angular momentum annihilates constant wave functions. -/
@[simp]
theorem orbitalAngularMomentumAlong_const (b : Fin 3 → ℝ) (v : V) :
    orbitalAngularMomentumAlong b (fun _ ↦ v) = 0 := by
  ext x
  simp [orbitalAngularMomentumAlong_def]

/-- The orbital angular momentum of the zero wave function vanishes. -/
@[simp]
theorem orbitalAngularMomentumAlong_zero (b : Fin 3 → ℝ) :
    orbitalAngularMomentumAlong b (0 : ℝ³ → V) = 0 := by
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

/-- The orbital angular momentum commutes with negation of the wave function. -/
@[simp]
theorem orbitalAngularMomentumAlong_neg (b : Fin 3 → ℝ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong b (-ψ) = -orbitalAngularMomentumAlong b ψ := by
  ext x
  simp [orbitalAngularMomentumAlong_def, fderiv_neg]

/-- The orbital angular momentum is subtractive on wave functions differentiable at the point. -/
theorem orbitalAngularMomentumAlong_sub (b : Fin 3 → ℝ) {ψ φ : ℝ³ → V} {x : ℝ³}
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    orbitalAngularMomentumAlong b (ψ - φ) x =
      orbitalAngularMomentumAlong b ψ x - orbitalAngularMomentumAlong b φ x := by
  simp [orbitalAngularMomentumAlong_def, fderiv_sub hψ hφ, smul_sub]
  abel

/-- The orbital angular momentum is complex-linear: `L · b (c ψ) = c (L · b ψ)` for a constant
`c : ℂ`, whatever the regularity of `ψ`. -/
@[simp]
theorem orbitalAngularMomentumAlong_const_smul (b : Fin 3 → ℝ) (c : ℂ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong b (c • ψ) = c • orbitalAngularMomentumAlong b ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · ext x
    simp [orbitalAngularMomentumAlong_def]
  let := invertibleOfNonzero hc
  ext x
  simp [orbitalAngularMomentumAlong_def, fderiv_const_smul_of_invertible, smul_comm c I]

/-- The Leibniz rule for the orbital angular momentum and a scalar function `g`, in the form
`L · b (fun r ↦ g r • ψ r) = g (L · b ψ) + (L · b g) ψ`. -/
theorem orbitalAngularMomentumAlong_fun_smul (b : Fin 3 → ℝ) {g : ℝ³ → ℂ} {ψ : ℝ³ → V}
    {x : ℝ³} (hg : DifferentiableAt ℝ g x) (hψ : DifferentiableAt ℝ ψ x) :
    orbitalAngularMomentumAlong b (fun y ↦ g y • ψ y) x =
      g x • orbitalAngularMomentumAlong b ψ x + orbitalAngularMomentumAlong b g x • ψ x := by
  simp only [orbitalAngularMomentumAlong_def, fderiv_fun_smul hg hψ]
  simp [smul_add, smul_smul, mul_comm, neg_smul, add_comm]

/-- The Leibniz rule for the orbital angular momentum and a scalar function `g`:
`L · b (g ψ) = g (L · b ψ) + (L · b g) ψ`. -/
theorem orbitalAngularMomentumAlong_smul (b : Fin 3 → ℝ) {g : ℝ³ → ℂ} {ψ : ℝ³ → V} {x : ℝ³}
    (hg : DifferentiableAt ℝ g x) (hψ : DifferentiableAt ℝ ψ x) :
    orbitalAngularMomentumAlong b (g • ψ) x =
      g x • orbitalAngularMomentumAlong b ψ x + orbitalAngularMomentumAlong b g x • ψ x :=
  orbitalAngularMomentumAlong_fun_smul b hg hψ

/-- The Leibniz rule for the orbital angular momentum and an operator-valued function `A`:
`L · b (A ψ) = A (L · b ψ) + (L · b A) ψ`, where `L · b A` is the orbital angular momentum of
`A : ℝ³ → V →L[ℂ] W` as a function with values in the space of operators. -/
theorem orbitalAngularMomentumAlong_clm_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (b : Fin 3 → ℝ) {A : ℝ³ → V →L[ℂ] W} {ψ : ℝ³ → V} {x : ℝ³}
    (hA : DifferentiableAt ℝ A x) (hψ : DifferentiableAt ℝ ψ x) :
    orbitalAngularMomentumAlong b (fun y ↦ A y (ψ y)) x =
      A x (orbitalAngularMomentumAlong b ψ x) + orbitalAngularMomentumAlong b A x (ψ x) := by
  set R := ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ
  have h : HasFDerivAt (fun y ↦ A y (ψ y))
      ((R (A x)).comp (fderiv ℝ ψ x) + (R.comp (fderiv ℝ A x)).flip (ψ x)) x :=
    (R.hasFDerivAt.comp x hA.hasFDerivAt).clm_apply hψ.hasFDerivAt
  simp [orbitalAngularMomentumAlong_def, h.fderiv, R, smul_add, add_comm]

/-- The orbital angular momentum annihilates every radial wave function `r ↦ f (|r|)`, whatever
the regularity of the profile `f`. -/
@[simp]
theorem orbitalAngularMomentumAlong_comp_norm (b : Fin 3 → ℝ) (f : ℝ → V) :
    orbitalAngularMomentumAlong b (fun y ↦ f ‖y‖) = 0 := by
  ext x
  by_cases hg : DifferentiableAt ℝ (fun y : ℝ³ ↦ f ‖y‖) x
  swap
  · simp [orbitalAngularMomentumAlong_def, fderiv_zero_of_not_differentiableAt hg]
  set w := euclideanCrossProduct (toLp 2 b) x with hw
  -- `|x - t w| = |x + t w|` because `w ⊥ x`, so the derivatives along `±w` agree.
  have heven : (fun t : ℝ ↦ f ‖x + t • -w‖) = fun t : ℝ ↦ f ‖x + t • w‖ := by
    funext t
    have hperp : inner ℝ (t • w) x = 0 := by
      rw [real_inner_smul_left, real_inner_comm, hw, inner_euclideanCrossProduct_self, mul_zero]
    rw [smul_neg, ← sub_eq_add_neg, norm_sub_eq_norm_add hperp]
  have h : fderiv ℝ (fun y ↦ f ‖y‖) x w = 0 := by
    have hline (v : ℝ³) : HasDerivAt (fun t : ℝ ↦ f ‖x + t • v‖)
        (fderiv ℝ (fun y ↦ f ‖y‖) x v) 0 :=
      HasFDerivAt.hasLineDerivAt hg.hasFDerivAt v
    have h := (hline (-w)).unique (heven ▸ hline w)
    rw [map_neg] at h
    linear_combination (norm := module) (-(1 / 2 : ℝ)) • h
  simp [orbitalAngularMomentumAlong_def, ← hw, h]

/-! #### Linearity in the axis -/

/-- The orbital angular momentum about the zero vector vanishes. -/
@[simp]
theorem orbitalAngularMomentumAlong_zero_left (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong 0 ψ = 0 := by
  ext x
  simp [orbitalAngularMomentumAlong_def]

/-- The orbital angular momentum is additive in the axis: `L · (b + c) = L · b + L · c`. -/
theorem orbitalAngularMomentumAlong_add_left (b c : Fin 3 → ℝ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong (b + c) ψ =
      orbitalAngularMomentumAlong b ψ + orbitalAngularMomentumAlong c ψ := by
  ext x
  simp [orbitalAngularMomentumAlong_def, smul_add, add_comm]

/-- The orbital angular momentum is real-homogeneous in the axis: `L · (t b) = t (L · b)`. -/
@[simp]
theorem orbitalAngularMomentumAlong_smul_left (t : ℝ) (b : Fin 3 → ℝ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong (t • b) ψ = (t : ℂ) • orbitalAngularMomentumAlong b ψ := by
  ext x
  simp [orbitalAngularMomentumAlong_def, Complex.coe_smul, smul_comm (t : ℝ) I]

/-- The orbital angular momentum about `-b` is minus that about `b`. -/
@[simp]
theorem orbitalAngularMomentumAlong_neg_left (b : Fin 3 → ℝ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong (-b) ψ = -orbitalAngularMomentumAlong b ψ := by
  ext x
  simp [orbitalAngularMomentumAlong_def]

/-- The orbital angular momentum is subtractive in the axis: `L · (b - c) = L · b - L · c`. -/
theorem orbitalAngularMomentumAlong_sub_left (b c : Fin 3 → ℝ) (ψ : ℝ³ → V) :
    orbitalAngularMomentumAlong (b - c) ψ =
      orbitalAngularMomentumAlong b ψ - orbitalAngularMomentumAlong c ψ := by
  rw [sub_eq_add_neg, orbitalAngularMomentumAlong_add_left, orbitalAngularMomentumAlong_neg_left,
    ← sub_eq_add_neg]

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

/-- The total angular momentum of a constant wave function is the spin acting on its value. -/
@[simp]
theorem totalAngularMomentumAlong_const (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    (v : V) : totalAngularMomentumAlong b ρ (fun _ ↦ v) = fun _ ↦ ρ.Jalong b v := by
  ext x
  simp [totalAngularMomentumAlong_def]

/-- The total angular momentum of the zero wave function vanishes. -/
@[simp]
theorem totalAngularMomentumAlong_zero (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V) :
    totalAngularMomentumAlong b ρ (0 : ℝ³ → V) = 0 := by
  ext x
  simp [totalAngularMomentumAlong_def]

/-- At the origin the total angular momentum is the spin acting on the value of the wave
function. -/
@[simp]
theorem totalAngularMomentumAlong_apply_zero (b : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) (ψ : ℝ³ → V) :
    totalAngularMomentumAlong b ρ ψ 0 = ρ.Jalong b (ψ 0) := by
  simp [totalAngularMomentumAlong_def]

/-- The total angular momentum is additive on wave functions differentiable at the point. -/
theorem totalAngularMomentumAlong_add (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    {ψ φ : ℝ³ → V} {x : ℝ³} (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    totalAngularMomentumAlong b ρ (ψ + φ) x =
      totalAngularMomentumAlong b ρ ψ x + totalAngularMomentumAlong b ρ φ x := by
  simp only [totalAngularMomentumAlong_def, orbitalAngularMomentumAlong_add b hψ hφ,
    Pi.add_apply, map_add]
  abel

/-- The total angular momentum commutes with negation of the wave function. -/
@[simp]
theorem totalAngularMomentumAlong_neg (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    (ψ : ℝ³ → V) : totalAngularMomentumAlong b ρ (-ψ) = -totalAngularMomentumAlong b ρ ψ := by
  ext x
  simp [totalAngularMomentumAlong_def, add_comm]

/-- The total angular momentum is subtractive on wave functions differentiable at the point. -/
theorem totalAngularMomentumAlong_sub (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    {ψ φ : ℝ³ → V} {x : ℝ³} (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    totalAngularMomentumAlong b ρ (ψ - φ) x =
      totalAngularMomentumAlong b ρ ψ x - totalAngularMomentumAlong b ρ φ x := by
  simp only [totalAngularMomentumAlong_def, orbitalAngularMomentumAlong_sub b hψ hφ,
    Pi.sub_apply, map_sub]
  abel

/-- The total angular momentum is complex-linear: `J · b (c ψ) = c (J · b ψ)` for a constant
`c : ℂ`, whatever the regularity of `ψ`. -/
@[simp]
theorem totalAngularMomentumAlong_const_smul (b : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) (c : ℂ) (ψ : ℝ³ → V) :
    totalAngularMomentumAlong b ρ (c • ψ) = c • totalAngularMomentumAlong b ρ ψ := by
  ext x
  simp [totalAngularMomentumAlong_def, smul_add]

/-- The total angular momentum about the zero vector vanishes. -/
@[simp]
theorem totalAngularMomentumAlong_zero_left (ρ : AngularMomentumRepresentation V) (ψ : ℝ³ → V) :
    totalAngularMomentumAlong 0 ρ ψ = 0 := by
  ext x
  simp [totalAngularMomentumAlong_def]

/-- The total angular momentum is additive in the axis: `J · (b + c) = J · b + J · c`. -/
theorem totalAngularMomentumAlong_add_left (b c : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) (ψ : ℝ³ → V) :
    totalAngularMomentumAlong (b + c) ρ ψ =
      totalAngularMomentumAlong b ρ ψ + totalAngularMomentumAlong c ρ ψ := by
  ext x
  simp only [totalAngularMomentumAlong_def, orbitalAngularMomentumAlong_add_left,
    AngularMomentumRepresentation.Jalong_add, Pi.add_apply, LinearMap.add_apply]
  abel

/-- The total angular momentum is real-homogeneous in the axis: `J · (t b) = t (J · b)`. -/
@[simp]
theorem totalAngularMomentumAlong_smul_left (t : ℝ) (b : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) (ψ : ℝ³ → V) :
    totalAngularMomentumAlong (t • b) ρ ψ = (t : ℂ) • totalAngularMomentumAlong b ρ ψ := by
  ext x
  simp [totalAngularMomentumAlong_def, smul_add]

/-- The total angular momentum about `-b` is minus that about `b`. -/
@[simp]
theorem totalAngularMomentumAlong_neg_left (b : Fin 3 → ℝ) (ρ : AngularMomentumRepresentation V)
    (ψ : ℝ³ → V) : totalAngularMomentumAlong (-b) ρ ψ = -totalAngularMomentumAlong b ρ ψ := by
  ext x
  simp [totalAngularMomentumAlong_def, add_comm]

/-- The total angular momentum is subtractive in the axis: `J · (b - c) = J · b - J · c`. -/
theorem totalAngularMomentumAlong_sub_left (b c : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) (ψ : ℝ³ → V) :
    totalAngularMomentumAlong (b - c) ρ ψ =
      totalAngularMomentumAlong b ρ ψ - totalAngularMomentumAlong c ρ ψ := by
  rw [sub_eq_add_neg, totalAngularMomentumAlong_add_left, totalAngularMomentumAlong_neg_left,
    ← sub_eq_add_neg]

/-- An operator field `A : ℝ³ → V →L[ℂ] V` commutes with the total angular momentum,
`J · b (A ψ) = A (J · b ψ)` at a point `r` at which `A` and the wave function `ψ` are
differentiable, as soon as its orbital angular momentum there is the commutator with the spin,
`(L · b A)(r) = A(r) (S · b) - (S · b) A(r)`: the change of `A` under a rotation of the position
is undone by the same rotation of the spin. -/
theorem totalAngularMomentumAlong_clm_apply (b : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) {A : ℝ³ → V →L[ℂ] V} {ψ : ℝ³ → V} {x : ℝ³}
    (hA : DifferentiableAt ℝ A x) (hψ : DifferentiableAt ℝ ψ x)
    (hAρ : ∀ v, orbitalAngularMomentumAlong b A x v = A x (ρ.Jalong b v) - ρ.Jalong b (A x v)) :
    totalAngularMomentumAlong b ρ (fun y ↦ A y (ψ y)) x =
      A x (totalAngularMomentumAlong b ρ ψ x) := by
  simp only [totalAngularMomentumAlong_def, orbitalAngularMomentumAlong_clm_apply b hA hψ, hAρ,
    map_add]
  abel

/-- Multiplication by a radial function `r ↦ f (|r|)` commutes with the total angular momentum
at every point at which the radial function and the wave function are differentiable. -/
theorem totalAngularMomentumAlong_smul_comp_norm (b : Fin 3 → ℝ)
    (ρ : AngularMomentumRepresentation V) {f : ℝ → ℂ} {ψ : ℝ³ → V} {x : ℝ³}
    (hf : DifferentiableAt ℝ (fun y ↦ f ‖y‖) x) (hψ : DifferentiableAt ℝ ψ x) :
    totalAngularMomentumAlong b ρ (fun y ↦ f ‖y‖ • ψ y) x =
      f ‖x‖ • totalAngularMomentumAlong b ρ ψ x := by
  have hL := orbitalAngularMomentumAlong_comp_norm b fun s ↦ f s • ContinuousLinearMap.id ℂ V
  have h := totalAngularMomentumAlong_clm_apply b ρ
    (A := fun y ↦ f ‖y‖ • ContinuousLinearMap.id ℂ V) (hf.smul_const _) hψ fun v ↦ by simp [hL]
  simpa using h

end EpsilonEridani.QuantumMechanics
