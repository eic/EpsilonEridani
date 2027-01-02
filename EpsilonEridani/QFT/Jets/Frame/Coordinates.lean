/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.PosSemidefExtensions
import TauCeti.Data.Matrix.DotProduct

/-!
# Spatial coordinates of a frame

A frame records a time direction and no spatial axes. Quantities with spatial indices, such as the
momentum tensor `∑ p_i p_j / |p|` of a final state, need a choice of axes. This file describes such
a choice by the coordinates it assigns to momenta: a linear map `x : V → ℝ^ι` is a system of
**spatial coordinates** for the frame when `-g a_s b_s = ∑_i x_i(a) x_i(b)`, that is, when it
carries the spatial pairing to the dot product. For a Minkowski form the components along any
orthonormal basis of the space of spatial momenta, a triad in the signature `+---`, are such a
system.

Spatial coordinates exist for every form that is symmetric and nonpositive on spatial momenta and of
finite rank there, in particular on a finite-dimensional momentum space, and as many of them suffice
as that rank, which is at most the number of spatial dimensions. Conversely, a form with a system of
spatial coordinates is symmetric and nonpositive on spatial momenta.
Nothing is asked of the pairings of spatial momenta with the frame vector. The form need not be
definite on spatial momenta: a momentum whose spatial part is null for `g` has all its coordinates
zero.

## Main definitions

* `Frame.IsSpatialCoordinates F x`: the linear map `x` is a system of spatial coordinates for `F`.

## Main statements

* `Frame.IsSpatialCoordinates.spatialNorm_sq`,
  `Frame.IsSpatialCoordinates.spatialNorm_mul_spatialNorm_mul_cosAngle`: spatial norms and
  opening angles are those of the coordinate vectors.
* `Frame.IsSpatialCoordinates.apply_spatialPart`, `Frame.IsSpatialCoordinates.apply_n`: spatial
  coordinates only see the spatial part of a momentum, and vanish on the frame vector.
* `Frame.IsSpatialCoordinates.isSymm_restrict_range_spatialPart`,
  `Frame.IsSpatialCoordinates.apply_spatialPart_self_nonpos`: a form with a system of spatial
  coordinates is symmetric and nonpositive on spatial momenta.
* `Frame.IsSpatialCoordinates.mulVecLin_comp`: a matrix `Q` with `Qᵀ * Q = 1`, such as a change of
  orthonormal axes, takes spatial coordinates to spatial coordinates.
* `Frame.exists_isSpatialCoordinates_of_rank_range_le`, `Frame.exists_isSpatialCoordinates`: for a
  form symmetric and nonpositive on spatial momenta, a system of `d` spatial coordinates exists,
  with `d` any finite bound on the rank of the form on spatial momenta, and in particular, on a
  finite-dimensional momentum space, with `d` the dimension of the space of spatial parts.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Module (finrank)
open scoped Matrix

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} {ι : Type*} [Fintype ι]

/-- A linear map `x : V → ℝ^ι` is a system of **spatial coordinates** for a frame when it carries
the spatial pairing to the dot product, `-g a_s b_s = ∑_i x_i(a) x_i(b)`. -/
def IsSpatialCoordinates (F : Frame g) (x : V →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ a b, -g (F.spatialPart a) (F.spatialPart b) = x a ⬝ᵥ x b

variable {F : Frame g} {x : V →ₗ[ℝ] (ι → ℝ)}

theorem isSpatialCoordinates_iff :
    F.IsSpatialCoordinates x ↔ ∀ a b, -g (F.spatialPart a) (F.spatialPart b) = x a ⬝ᵥ x b :=
  Iff.rfl

namespace IsSpatialCoordinates

/-- The spatial pairing in spatial coordinates. -/
theorem neg_apply_spatialPart (hx : F.IsSpatialCoordinates x) (a b : V) :
    -g (F.spatialPart a) (F.spatialPart b) = x a ⬝ᵥ x b :=
  hx a b

/-- A form with a system of spatial coordinates is symmetric on spatial momenta. -/
theorem isSymm_restrict_range_spatialPart (hx : F.IsSpatialCoordinates x) :
    (g.restrict (LinearMap.range F.spatialPart)).IsSymm :=
  F.isSymm_restrict_range_spatialPart_iff.2 fun a b => neg_injective <| by
    rw [hx.neg_apply_spatialPart, hx.neg_apply_spatialPart, dotProduct_comm]

/-- A form with a system of spatial coordinates is nonpositive on spatial momenta. -/
theorem apply_spatialPart_self_nonpos (hx : F.IsSpatialCoordinates x) (p : V) :
    g (F.spatialPart p) (F.spatialPart p) ≤ 0 := by
  rw [← neg_nonneg, hx.neg_apply_spatialPart]
  exact Matrix.dotProduct_self_nonneg _

/-- The spatial norm is the Euclidean norm of the coordinate vector. -/
theorem spatialNorm_sq (hx : F.IsSpatialCoordinates x) (p : V) :
    F.spatialNorm p ^ 2 = x p ⬝ᵥ x p := by
  rw [spatialNorm_def, hx.neg_apply_spatialPart, Real.sq_sqrt (Matrix.dotProduct_self_nonneg _)]

/-- The coordinates of a momentum vanish exactly when its spatial norm does. -/
theorem apply_eq_zero_iff (hx : F.IsSpatialCoordinates x) {p : V} :
    x p = 0 ↔ F.spatialNorm p = 0 := by
  rw [← dotProduct_self_eq_zero, ← hx.spatialNorm_sq, pow_eq_zero_iff two_ne_zero]

/-- The coordinates of the frame vector vanish. -/
@[simp]
theorem apply_n (hx : F.IsSpatialCoordinates x) : x F.n = 0 :=
  hx.apply_eq_zero_iff.2 F.spatialNorm_n

/-- Spatial coordinates only see the spatial part of a momentum. -/
@[simp]
theorem apply_spatialPart (hx : F.IsSpatialCoordinates x) (p : V) :
    x (F.spatialPart p) = x p := by
  simp [spatialPart_apply, hx.apply_n]

/-- The opening angle is that of the coordinate vectors, `|a| |b| cos θ_ab = x(a) · x(b)`. -/
theorem spatialNorm_mul_spatialNorm_mul_cosAngle (hx : F.IsSpatialCoordinates x) (a b : V) :
    F.spatialNorm a * F.spatialNorm b * F.cosAngle a b = x a ⬝ᵥ x b := by
  rw [mul_comm, F.cosAngle_mul_spatialNorm_mul_spatialNorm hx.isSymm_restrict_range_spatialPart
    hx.apply_spatialPart_self_nonpos, hx.neg_apply_spatialPart]

/-- **Change of axes**: a matrix `Q` with orthonormal columns, such as an orthogonal matrix, takes
spatial coordinates to spatial coordinates. -/
theorem mulVecLin_comp {κ : Type*} [Fintype κ] [DecidableEq ι] (hx : F.IsSpatialCoordinates x)
    {Q : Matrix κ ι ℝ} (hQ : Qᵀ * Q = 1) : F.IsSpatialCoordinates (Q.mulVecLin ∘ₗ x) := by
  refine isSpatialCoordinates_iff.2 fun a b => ?_
  rw [hx.neg_apply_spatialPart, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

end IsSpatialCoordinates

variable (F)

/-- A form symmetric and nonpositive on spatial momenta, as a Minkowski form is, has `d` spatial
coordinates whenever its rank on spatial momenta is at most `d`. The momentum space may be
infinite-dimensional. -/
theorem exists_isSpatialCoordinates_of_rank_range_le
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ}
    (hd : Module.rank ℝ (LinearMap.range (g.restrict (LinearMap.range F.spatialPart))) ≤ d) :
    ∃ x : V →ₗ[ℝ] (Fin d → ℝ), F.IsSpatialCoordinates x := by
  obtain ⟨x, hx⟩ := (F.isPosSemidef_neg_restrict_range_spatialPart hg hs)
    |>.exists_linearMap_apply_eq_dotProduct_of_rank_range_le (d := d)
      (by rwa [LinearMap.range_neg])
  refine ⟨x ∘ₗ F.spatialPart.rangeRestrict, fun a b => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hx]
  simp

/-- On a finite-dimensional momentum space, a form symmetric and nonpositive on spatial momenta, as
a Minkowski form is, has spatial coordinates, as many as the dimension of the space of spatial
parts. -/
theorem exists_isSpatialCoordinates [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) :
    ∃ x : V →ₗ[ℝ] (Fin (finrank ℝ (LinearMap.range F.spatialPart)) → ℝ),
      F.IsSpatialCoordinates x :=
  F.exists_isSpatialCoordinates_of_rank_range_le hg hs
    ((rank_range_le _).trans_eq (Module.finrank_eq_rank _ _).symm)

end Frame

end Jets
end QFT
end EpsilonEridani
