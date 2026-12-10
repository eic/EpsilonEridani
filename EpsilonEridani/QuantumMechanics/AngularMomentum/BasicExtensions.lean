/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.Basic

/-!
# The component of angular momentum along a vector

For an angular momentum representation `ρ` with Cartesian components `Jx, Jy, Jz`, the component
of the angular momentum along a real three-vector `b` is `J · b = b₀ Jx + b₁ Jy + b₂ Jz`
(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong`). It is real-linear in `b`; for a unit
vector `b` it is the generator of rotations about `b`.

## Main definitions

* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong ρ b`: the component `J · b` of the
  angular momentum along `b`.

## Main results

* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.Jalong_add`, `Jalong_smul`, `Jalong_zero`,
  `Jalong_neg`, `Jalong_sub`: `J · b` is real-linear in `b`.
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

end PhyslibAlpha.Sl2.AngularMomentumRepresentation
