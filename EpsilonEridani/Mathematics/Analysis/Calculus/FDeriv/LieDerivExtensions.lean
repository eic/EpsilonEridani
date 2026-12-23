/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.LieDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Linearity and Leibniz rules for the Lie derivative along a vector field

Tau Ceti's `TauCeti.lieDeriv 𝕜 g u y = fderiv 𝕜 g y (u y)` is the derivative of a map `g : E → F`
along a vector field `u : E → E`. This file records its interaction with the operations on maps
and on fields, between normed spaces.

## Main statements

* `TauCeti.lieDeriv_eq_of_hasDerivAt`: at a point of differentiability, the Lie derivative is the
  derivative of `g` along the line `t ↦ y + t • u y`.
* `TauCeti.lieDeriv_const`, `TauCeti.lieDeriv_add_left`, `TauCeti.lieDeriv_neg_left`,
  `TauCeti.lieDeriv_sub_left`, `TauCeti.lieDeriv_const_smul_left`: linearity in the map, with
  differentiability assumed only for sums and differences.
* `TauCeti.lieDeriv_add_right`, `TauCeti.lieDeriv_neg_right`, `TauCeti.lieDeriv_sub_right`,
  `TauCeti.lieDeriv_smul_right`: linearity in the vector field, with no regularity assumption.
* `TauCeti.lieDeriv_smul`, `TauCeti.lieDeriv_fun_smul`: the Leibniz rule for a scalar function
  times a map.
* `TauCeti.lieDeriv_clm_apply`: the Leibniz rule for an operator-valued map applied to a map.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- At a point `y` at which `g` is differentiable, the Lie derivative along `u` is the derivative
at `t = 0` of `g` along the line `t ↦ y + t • u y`. -/
theorem lieDeriv_eq_of_hasDerivAt {g : E → F} {u : E → E} {y : E} {v : F}
    (hg : DifferentiableAt 𝕜 g y) (h : HasDerivAt (fun t : 𝕜 ↦ g (y + t • u y)) v 0) :
    lieDeriv 𝕜 g u y = v := by
  rw [lieDeriv_apply, (HasFDerivAt.hasLineDerivAt hg.hasFDerivAt (u y)).unique h]

/-- The Lie derivative of a constant map vanishes. -/
@[simp]
theorem lieDeriv_const (u : E → E) (c : F) : lieDeriv 𝕜 (fun _ ↦ c) u = 0 := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative is additive on maps differentiable at the point. -/
theorem lieDeriv_add_left {g h : E → F} (u : E → E) {y : E} (hg : DifferentiableAt 𝕜 g y)
    (hh : DifferentiableAt 𝕜 h y) :
    lieDeriv 𝕜 (g + h) u y = lieDeriv 𝕜 g u y + lieDeriv 𝕜 h u y := by
  simp [lieDeriv_apply, fderiv_add hg hh]

/-- The Lie derivative commutes with negation of the map. -/
@[simp]
theorem lieDeriv_neg_left (g : E → F) (u : E → E) : lieDeriv 𝕜 (-g) u = -lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply, fderiv_neg]

/-- The Lie derivative is subtractive on maps differentiable at the point. -/
theorem lieDeriv_sub_left {g h : E → F} (u : E → E) {y : E} (hg : DifferentiableAt 𝕜 g y)
    (hh : DifferentiableAt 𝕜 h y) :
    lieDeriv 𝕜 (g - h) u y = lieDeriv 𝕜 g u y - lieDeriv 𝕜 h u y := by
  simp [lieDeriv_apply, fderiv_sub hg hh]

/-- The Lie derivative commutes with multiplication of the map by a constant from a division ring,
whatever the regularity of the map. -/
@[simp]
theorem lieDeriv_const_smul_left {R : Type*} [DivisionRing R] [Module R F] [SMulCommClass 𝕜 R F]
    [ContinuousConstSMul R F] (c : R) (g : E → F) (u : E → E) :
    lieDeriv 𝕜 (c • g) u = c • lieDeriv 𝕜 g u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  let := invertibleOfNonzero hc
  ext y
  simp [lieDeriv_apply, fderiv_const_smul_of_invertible]

/-- The Lie derivative is additive in the vector field. -/
theorem lieDeriv_add_right (g : E → F) (u v : E → E) :
    lieDeriv 𝕜 g (u + v) = lieDeriv 𝕜 g u + lieDeriv 𝕜 g v := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative along `-u` is minus that along `u`. -/
@[simp]
theorem lieDeriv_neg_right (g : E → F) (u : E → E) : lieDeriv 𝕜 g (-u) = -lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative is subtractive in the vector field. -/
theorem lieDeriv_sub_right (g : E → F) (u v : E → E) :
    lieDeriv 𝕜 g (u - v) = lieDeriv 𝕜 g u - lieDeriv 𝕜 g v := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative is homogeneous in the vector field. -/
@[simp]
theorem lieDeriv_smul_right (g : E → F) (c : 𝕜) (u : E → E) :
    lieDeriv 𝕜 g (c • u) = c • lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply]

section Leibniz

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F]

/-- The Leibniz rule for the Lie derivative of a scalar function `c` times a map `g`, in the form
`D (fun y ↦ c y • g y) = c • D g + (D c) • g`. -/
theorem lieDeriv_fun_smul {c : E → 𝕜'} {g : E → F} (u : E → E) {y : E}
    (hc : DifferentiableAt 𝕜 c y) (hg : DifferentiableAt 𝕜 g y) :
    lieDeriv 𝕜 (fun z ↦ c z • g z) u y = c y • lieDeriv 𝕜 g u y + lieDeriv 𝕜 c u y • g y := by
  simp [lieDeriv_apply, fderiv_fun_smul hc hg]

/-- The Leibniz rule for the Lie derivative of a scalar function `c` times a map `g`:
`D (c • g) = c • D g + (D c) • g`. -/
theorem lieDeriv_smul {c : E → 𝕜'} {g : E → F} (u : E → E) {y : E}
    (hc : DifferentiableAt 𝕜 c y) (hg : DifferentiableAt 𝕜 g y) :
    lieDeriv 𝕜 (c • g) u y = c y • lieDeriv 𝕜 g u y + lieDeriv 𝕜 c u y • g y :=
  lieDeriv_fun_smul u hc hg

/-- The Leibniz rule for the Lie derivative of an operator-valued map `A` applied to a map `g`:
`D (A g) = A (D g) + (D A) g`. The operators may be linear over a larger field `𝕜'` than the one
over which the derivative is taken. -/
theorem lieDeriv_clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G] {A : E → F →L[𝕜'] G} {g : E → F} (u : E → E)
    {y : E} (hA : DifferentiableAt 𝕜 A y) (hg : DifferentiableAt 𝕜 g y) :
    lieDeriv 𝕜 (fun z ↦ A z (g z)) u y = A y (lieDeriv 𝕜 g u y) + lieDeriv 𝕜 A u y (g y) := by
  set R := ContinuousLinearMap.restrictScalarsL 𝕜' F G 𝕜 𝕜
  have h : HasFDerivAt (fun z ↦ A z (g z))
      ((R (A y)).comp (fderiv 𝕜 g y) + (R.comp (fderiv 𝕜 A y)).flip (g y)) y :=
    (R.hasFDerivAt.comp y hA.hasFDerivAt).clm_apply hg.hasFDerivAt
  simp [lieDeriv_apply, h.fderiv, R]

end Leibniz

end TauCeti
