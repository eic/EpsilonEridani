/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.LieDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Linearity and Leibniz rules for the Lie derivative along a vector field

Tau Ceti's `TauCeti.lieDeriv 𝕜 g u y = fderiv 𝕜 g y (u y)` is the derivative of a map `g : E → F`
along a vector field `u : E → E`. This file records its interaction with the operations on maps
and on fields: the linearity rules between topological vector spaces, as general as Mathlib's
rules for `fderiv`, and the Leibniz rules between normed spaces.

## Main statements

* `TauCeti.lieDeriv_eq_of_hasDerivAt`: at a point of differentiability, the Lie derivative is the
  derivative of `g` along the line `t ↦ y + t • u y`.
* `TauCeti.lieDeriv_const`, `TauCeti.lieDeriv_add_left`, `TauCeti.lieDeriv_neg_left`,
  `TauCeti.lieDeriv_sub_left`, `TauCeti.lieDeriv_const_smul_left`: linearity in the map, with
  differentiability assumed only for sums and differences.
* `TauCeti.lieDeriv_add_right`, `TauCeti.lieDeriv_neg_right`, `TauCeti.lieDeriv_sub_right`,
  `TauCeti.lieDeriv_const_smul_right`: linearity in the vector field, with no regularity assumption.
* `TauCeti.lieDeriv_smul`, `TauCeti.lieDeriv_fun_smul`: the Leibniz rule for a scalar function
  times a map.
* `TauCeti.lieDeriv_clm_apply`: the Leibniz rule for an operator-valued map applied to a map,
  from `HasFDerivAt.clm_apply_restrictScalars`, the derivative of an operator-valued map linear over
  a larger field applied to a map.
* `Filter.EventuallyEq.lieDeriv_eq`: the Lie derivative at a point depends only on the germ of the
  map there.
* `TauCeti.lieDeriv_comp_norm_eq_zero`: the Lie derivative of a radial map `y ↦ f ‖y‖` vanishes
  at a point `x` at which the vector field is orthogonal to `x`.
-/

public section

open Filter Topology

namespace TauCeti

section TopologicalVectorSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The Lie derivative at a point depends only on the germ of the map at that point. -/
theorem _root_.Filter.EventuallyEq.lieDeriv_eq {g₁ g : E → F} {y : E} (h : g₁ =ᶠ[𝓝 y] g)
    (u : E → E) : lieDeriv 𝕜 g₁ u y = lieDeriv 𝕜 g u y := by
  rw [lieDeriv_apply, lieDeriv_apply, h.fderiv_eq]

/-- The Lie derivative of a constant map vanishes. -/
@[simp]
theorem lieDeriv_const (u : E → E) (c : F) : lieDeriv 𝕜 (fun _ ↦ c) u = 0 := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative is additive on maps differentiable at the point. -/
theorem lieDeriv_add_left [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F]
    [ContinuousSMul 𝕜 F] [T2Space F] {g h : E → F} (u : E → E) {y : E}
    (hg : DifferentiableAt 𝕜 g y) (hh : DifferentiableAt 𝕜 h y) :
    lieDeriv 𝕜 (g + h) u y = lieDeriv 𝕜 g u y + lieDeriv 𝕜 h u y := by
  simp [lieDeriv_apply, fderiv_add hg hh]

/-- The Lie derivative commutes with negation of the map. -/
@[simp]
theorem lieDeriv_neg_left [ContinuousAdd E] [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [T2Space F] (g : E → F) (u : E → E) :
    lieDeriv 𝕜 (-g) u = -lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply, fderiv_neg]

/-- The Lie derivative is subtractive on maps differentiable at the point. -/
theorem lieDeriv_sub_left [ContinuousAdd E] [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [T2Space F] {g h : E → F} (u : E → E) {y : E}
    (hg : DifferentiableAt 𝕜 g y) (hh : DifferentiableAt 𝕜 h y) :
    lieDeriv 𝕜 (g - h) u y = lieDeriv 𝕜 g u y - lieDeriv 𝕜 h u y := by
  simp [lieDeriv_apply, fderiv_sub hg hh]

/-- The Lie derivative commutes with multiplication of the map by a constant from a division
semiring, whatever the regularity of the map. -/
@[simp]
theorem lieDeriv_const_smul_left [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F]
    [ContinuousSMul 𝕜 F] [T2Space F] {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (g : E → F) (u : E → E) :
    lieDeriv 𝕜 (c • g) u = c • lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply, fderiv_const_smul_field]

/-- The Lie derivative is additive in the vector field. -/
@[simp]
theorem lieDeriv_add_right (g : E → F) (u v : E → E) :
    lieDeriv 𝕜 g (u + v) = lieDeriv 𝕜 g u + lieDeriv 𝕜 g v := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative along `-u` is minus that along `u`. -/
@[simp]
theorem lieDeriv_neg_right (g : E → F) (u : E → E) :
    lieDeriv 𝕜 g (-u) = -lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative is subtractive in the vector field. -/
@[simp]
theorem lieDeriv_sub_right (g : E → F) (u v : E → E) :
    lieDeriv 𝕜 g (u - v) = lieDeriv 𝕜 g u - lieDeriv 𝕜 g v := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative is homogeneous in the vector field. -/
@[simp]
theorem lieDeriv_const_smul_right (g : E → F) (c : 𝕜) (u : E → E) :
    lieDeriv 𝕜 g (c • u) = c • lieDeriv 𝕜 g u := by
  ext y
  simp [lieDeriv_apply]

end TopologicalVectorSpace

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- At a point `y` at which `g` is differentiable, the Lie derivative along `u` is the derivative
at `t = 0` of `g` along the line `t ↦ y + t • u y`. -/
theorem lieDeriv_eq_of_hasDerivAt {g : E → F} {u : E → E} {y : E} {v : F}
    (hg : DifferentiableAt 𝕜 g y) (h : HasDerivAt (fun t : 𝕜 ↦ g (y + t • u y)) v 0) :
    lieDeriv 𝕜 g u y = v := by
  rw [lieDeriv_apply, (HasFDerivAt.hasLineDerivAt hg.hasFDerivAt (u y)).unique h]

section Leibniz

variable {𝕜' : Type*} [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F] [IsBoundedSMul 𝕜' F]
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

end Leibniz

/-- The derivative of an operator-valued map `A`, linear over a larger field `𝕜'`, applied to a
map `g`: `D (A g) = A (D g) + (D A) g`, the operators being restricted to `𝕜`-linear ones. -/
theorem _root_.HasFDerivAt.clm_apply_restrictScalars {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G]
    {A : E → F →L[𝕜'] G} {A' : E →L[𝕜] F →L[𝕜'] G} {g : E → F} {g' : E →L[𝕜] F} {y : E}
    (hA : HasFDerivAt A A' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun z ↦ A z (g z))
      (((A y).restrictScalars 𝕜).comp g' +
        ((ContinuousLinearMap.restrictScalarsL 𝕜' F G 𝕜 𝕜).comp A').flip (g y)) y :=
  ((ContinuousLinearMap.restrictScalarsL 𝕜' F G 𝕜 𝕜).hasFDerivAt.comp y hA).clm_apply hg

/-- An operator-valued map `A`, linear over a larger field `𝕜'`, applied to a map `g` is
differentiable over `𝕜` at every point at which `A` and `g` are. -/
theorem _root_.DifferentiableAt.clm_apply_restrictScalars {𝕜' : Type*}
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G]
    [IsScalarTower 𝕜 𝕜' G] {A : E → F →L[𝕜'] G} {g : E → F} {y : E}
    (hA : DifferentiableAt 𝕜 A y) (hg : DifferentiableAt 𝕜 g y) :
    DifferentiableAt 𝕜 (fun z ↦ A z (g z)) y :=
  (hA.hasFDerivAt.clm_apply_restrictScalars hg.hasFDerivAt).differentiableAt

/-- The Leibniz rule for the Lie derivative of an operator-valued map `A` applied to a map `g`:
`D (A g) = A (D g) + (D A) g`. The operators may be linear over a larger field `𝕜'` than the one
over which the derivative is taken. -/
theorem lieDeriv_clm_apply {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G] {A : E → F →L[𝕜'] G} {g : E → F}
    (u : E → E) {y : E} (hA : DifferentiableAt 𝕜 A y) (hg : DifferentiableAt 𝕜 g y) :
    lieDeriv 𝕜 (fun z ↦ A z (g z)) u y = A y (lieDeriv 𝕜 g u y) + lieDeriv 𝕜 A u y (g y) := by
  simp [lieDeriv_apply, (hA.hasFDerivAt.clm_apply_restrictScalars hg.hasFDerivAt).fderiv]

end Normed

/-- The Lie derivative of a radial map `y ↦ f ‖y‖` on a real inner product space vanishes at a
point `x` at which the vector field is orthogonal to `x`, whatever the regularity of the profile
`f`: then `‖x + t u x‖` is even in `t`. -/
theorem lieDeriv_comp_norm_eq_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) {u : E → E} {x : E}
    (hu : inner ℝ x (u x) = 0) : lieDeriv ℝ (fun y ↦ f ‖y‖) u x = 0 := by
  by_cases hg : DifferentiableAt ℝ (fun y : E ↦ f ‖y‖) x
  swap
  · simp [lieDeriv_apply, fderiv_zero_of_not_differentiableAt hg]
  -- `|x - t u x| = |x + t u x|` because `u x ⊥ x`, so the derivatives along `±u x` agree.
  have heven : (fun t : ℝ ↦ f ‖x + t • -u x‖) = fun t : ℝ ↦ f ‖x + t • u x‖ := by
    funext t
    have hperp : inner ℝ (t • u x) x = 0 := by
      rw [real_inner_smul_left, real_inner_comm, hu, mul_zero]
    rw [smul_neg, ← sub_eq_add_neg, norm_sub_eq_norm_add hperp]
  have hline (v : E) : HasDerivAt (fun t : ℝ ↦ f ‖x + t • v‖) (fderiv ℝ (fun y ↦ f ‖y‖) x v) 0 :=
    HasFDerivAt.hasLineDerivAt hg.hasFDerivAt v
  have h := (hline (-u x)).unique (heven ▸ hline (u x))
  rw [map_neg] at h
  rw [lieDeriv_apply]
  linear_combination (norm := module) (-(1 / 2 : ℝ)) • h

end TauCeti
