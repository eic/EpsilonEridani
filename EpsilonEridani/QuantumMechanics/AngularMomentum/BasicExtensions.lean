/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# The component of angular momentum along a vector

For an angular momentum representation `ρ` with Cartesian components `Jx, Jy, Jz`, the component
of the angular momentum along a real three-vector `b` is `J · b = b₀ Jx + b₁ Jy + b₂ Jz`
(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong`). It is real-linear in `b`, it is `Jx`,
`Jy`, `Jz` at the standard basis vectors, and its commutators are
`[J · a, J · b] = i J · (a × b)`, the vector form of the commutation relations
`[Jx, Jy] = i Jz` (cyclically). For a unit vector `b` it is the generator of rotations about `b`.

## Implementation notes

The commutation relation is stated for the commutator bracket of `LieRing.ofAssociativeRing` on
`Module.End ℂ V`, in which PhyslibAlpha states the fields of
`PhyslibAlpha.Sl2.AngularMomentumRepresentation`.

## Main definitions

* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong ρ b`: the component `J · b` of the
  angular momentum along `b`.

## Main results

* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong_add`, `Jalong_smul`, `Jalong_zero`,
  `Jalong_neg`, `Jalong_sub`: `J · b` is real-linear in `b`.
* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong_single_zero`, `Jalong_single_one`,
  `Jalong_single_two`: `J · eₓ = Jx`, `J · e_y = Jy`, `J · e_z = Jz`.
* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.lie_Jalong_Jalong`:
  `[J · a, J · b] = i J · (a × b)`.
* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.trace_Jx`, `trace_Jy`, `trace_Jz`: each
  Cartesian component of an angular momentum is traceless, being a multiple of a commutator.
-/

public section

namespace PhyslibAlpha.Sl2.AngularMomentumRepresentation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The component `J · b = b₀ Jx + b₁ Jy + b₂ Jz` of the angular momentum of the representation
`ρ` along a real three-vector `b`. -/
noncomputable def Jalong (ρ : AngularMomentumRepresentation V) (b : Fin 3 → ℝ) :
    Module.End ℂ V :=
  (b 0 : ℂ) • ρ.Jx + (b 1 : ℂ) • ρ.Jy + (b 2 : ℂ) • ρ.Jz

/-- The defining formula `J · b = b₀ Jx + b₁ Jy + b₂ Jz`. -/
theorem Jalong_def (ρ : AngularMomentumRepresentation V) (b : Fin 3 → ℝ) :
    ρ.Jalong b = (b 0 : ℂ) • ρ.Jx + (b 1 : ℂ) • ρ.Jy + (b 2 : ℂ) • ρ.Jz :=
  (rfl)

/-- The component of the angular momentum along the zero vector vanishes. -/
@[simp]
theorem Jalong_zero (ρ : AngularMomentumRepresentation V) : ρ.Jalong 0 = 0 := by
  simp [Jalong_def]

/-- The component of the angular momentum is additive in the vector:
`J · (b + c) = J · b + J · c`. -/
@[simp]
theorem Jalong_add (ρ : AngularMomentumRepresentation V) (b c : Fin 3 → ℝ) :
    ρ.Jalong (b + c) = ρ.Jalong b + ρ.Jalong c := by
  simp only [Jalong_def, Pi.add_apply, Complex.ofReal_add, add_smul]
  abel

/-- The component of the angular momentum is homogeneous over `ℝ` in the vector:
`J · (t b) = t (J · b)`. -/
@[simp]
theorem Jalong_smul (ρ : AngularMomentumRepresentation V) (t : ℝ) (b : Fin 3 → ℝ) :
    ρ.Jalong (t • b) = (t : ℂ) • ρ.Jalong b := by
  simp only [Jalong_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_add, smul_smul]

/-- The component of the angular momentum along `-b` is `-(J · b)`. -/
@[simp]
theorem Jalong_neg (ρ : AngularMomentumRepresentation V) (b : Fin 3 → ℝ) :
    ρ.Jalong (-b) = -ρ.Jalong b := by
  rw [← neg_one_smul ℝ b, Jalong_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- The component of the angular momentum along `b - c` is `J · b - J · c`. -/
@[simp]
theorem Jalong_sub (ρ : AngularMomentumRepresentation V) (b c : Fin 3 → ℝ) :
    ρ.Jalong (b - c) = ρ.Jalong b - ρ.Jalong c := by
  rw [sub_eq_add_neg, Jalong_add, Jalong_neg, ← sub_eq_add_neg]

/-- The component of the angular momentum along the first basis vector is `Jx`. -/
@[simp]
theorem Jalong_single_zero (ρ : AngularMomentumRepresentation V) :
    ρ.Jalong (Pi.single 0 1) = ρ.Jx := by
  simp [Jalong_def]

/-- The component of the angular momentum along the second basis vector is `Jy`. -/
@[simp]
theorem Jalong_single_one (ρ : AngularMomentumRepresentation V) :
    ρ.Jalong (Pi.single 1 1) = ρ.Jy := by
  simp [Jalong_def]

/-- The component of the angular momentum along the third basis vector is `Jz`. -/
@[simp]
theorem Jalong_single_two (ρ : AngularMomentumRepresentation V) :
    ρ.Jalong (Pi.single 2 1) = ρ.Jz := by
  simp [Jalong_def]

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix

/-- The commutation relations in vector form: `[J · a, J · b] = i J · (a × b)`. -/
theorem lie_Jalong_Jalong (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    ⁅ρ.Jalong a, ρ.Jalong b⁆ = Complex.I • ρ.Jalong (a ⨯₃ b) := by
  have hyx : ⁅ρ.Jy, ρ.Jx⁆ = -(Complex.I • ρ.Jz) := by rw [← lie_skew, ρ.comm_xy]
  have hzy : ⁅ρ.Jz, ρ.Jy⁆ = -(Complex.I • ρ.Jx) := by rw [← lie_skew, ρ.comm_yz]
  have hxz : ⁅ρ.Jx, ρ.Jz⁆ = -(Complex.I • ρ.Jy) := by rw [← lie_skew, ρ.comm_zx]
  simp only [Jalong_def, add_lie, lie_add, smul_lie, lie_smul, lie_self, ρ.comm_xy, ρ.comm_yz,
    ρ.comm_zx, hyx, hzy, hxz]
  simp only [cross_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val, Complex.ofReal_sub,
    Complex.ofReal_mul]
  module

/-- The `z`-component of an angular momentum is traceless, being `-i [Jx, Jy]`. -/
@[simp]
theorem trace_Jz (ρ : AngularMomentumRepresentation V) : LinearMap.trace ℂ V ρ.Jz = 0 := by
  have h := LinearMap.trace_lie ρ.Jx ρ.Jy
  rw [ρ.comm_xy, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- The `x`-component of an angular momentum is traceless, being `-i [Jy, Jz]`. -/
@[simp]
theorem trace_Jx (ρ : AngularMomentumRepresentation V) : LinearMap.trace ℂ V ρ.Jx = 0 := by
  have h := LinearMap.trace_lie ρ.Jy ρ.Jz
  rw [ρ.comm_yz, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- The `y`-component of an angular momentum is traceless, being `-i [Jz, Jx]`. -/
@[simp]
theorem trace_Jy (ρ : AngularMomentumRepresentation V) : LinearMap.trace ℂ V ρ.Jy = 0 := by
  have h := LinearMap.trace_lie ρ.Jz ρ.Jx
  rw [ρ.comm_zx, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

end Lie

end PhyslibAlpha.Sl2.AngularMomentumRepresentation
