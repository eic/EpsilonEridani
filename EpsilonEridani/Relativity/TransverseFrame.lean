/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Relativity.LightConeBasis
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthonormal transverse frames

The negative Minkowski pairing on the plane transverse to a null direction and a companion
with nonzero pairing is positive definite. `TransverseFrame.ofNull` chooses Euclidean
coordinates, and `TransverseFrame.changeFrame` relates any two choices by a linear isometry.
-/

public section

namespace EpsilonEridani

open Lorentz.Vector
open scoped InnerProductSpace

/-- Orthonormal transverse coordinates for two Lorentz vectors.
The negative Minkowski pairing on their common orthogonal complement is the Euclidean
inner product used in the transverse Fourier phase. -/
@[ext]
structure TransverseFrame {d : ℕ} (n P : Lorentz.Vector (d + 1)) where
  /-- The coordinate equivalence onto the full Minkowski transverse plane. -/
  toLinearEquiv : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
    minkowskiProduct.toBilinForm.orthogonal (Submodule.span ℝ {n, P})
  /-- In these coordinates the Minkowski pairing is the negative Euclidean inner product. -/
  minkowskiProduct_eq (b c : EuclideanSpace ℝ (Fin d)) :
    ⟪(toLinearEquiv b : Lorentz.Vector (d + 1)), (toLinearEquiv c : Lorentz.Vector (d + 1))⟫ₘ =
      -⟪b, c⟫_ℝ

variable {d : ℕ} {n P : Lorentz.Vector (d + 1)}

attribute [simp] TransverseFrame.minkowskiProduct_eq

/-- Transverse frame vectors are orthogonal to the first spanning vector. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_n_left_eq_zero (e : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) : ⟪n, (e.toLinearEquiv b : Lorentz.Vector (d + 1))⟫ₘ = 0 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).1

/-- Transverse frame vectors are orthogonal to the second spanning vector. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_p_left_eq_zero (e : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) : ⟪P, (e.toLinearEquiv b : Lorentz.Vector (d + 1))⟫ₘ = 0 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).2

/-- The first spanning vector is orthogonal to the frame vectors in the right argument. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_n_right_eq_zero (e : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) : ⟪(e.toLinearEquiv b : Lorentz.Vector (d + 1)), n⟫ₘ = 0 := by
  rw [minkowskiProduct_symm _ n, e.minkowskiProduct_n_left_eq_zero]

/-- The second spanning vector is orthogonal to the frame vectors in the right argument. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_p_right_eq_zero (e : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) : ⟪(e.toLinearEquiv b : Lorentz.Vector (d + 1)), P⟫ₘ = 0 := by
  rw [minkowskiProduct_symm _ P, e.minkowskiProduct_p_left_eq_zero]

/-- Change from the coordinates of `e'` to those of `e` on the same transverse plane. -/
noncomputable def TransverseFrame.changeFrame (e e' : TransverseFrame n P) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (e'.toLinearEquiv.trans e.toLinearEquiv.symm).isometryOfInner fun x y => by
    simp only [LinearEquiv.trans_apply]
    apply neg_injective
    rw [← e.minkowskiProduct_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      e'.minkowskiProduct_eq]

/-- After changing coordinates, the two frame maps represent the same Lorentz vector. -/
@[simp]
theorem TransverseFrame.toLinearEquiv_changeFrame (e e' : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) :
    e.toLinearEquiv (e.changeFrame e' b) = e'.toLinearEquiv b := by
  simp [TransverseFrame.changeFrame]

/-- Changing between identical frames is the identity. -/
@[simp]
theorem TransverseFrame.changeFrame_self (e : TransverseFrame n P) :
    e.changeFrame e = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  simp [TransverseFrame.changeFrame]

/-- The inverse coordinate change exchanges the two frames. -/
@[simp]
theorem TransverseFrame.changeFrame_symm (e e' : TransverseFrame n P) :
    (e.changeFrame e').symm = e'.changeFrame e := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  simp [TransverseFrame.changeFrame, LinearIsometryEquiv.toLinearEquiv_symm,
    LinearEquiv.trans_symm]

/-- Successive coordinate changes compose to a direct change between the endpoint frames. -/
@[simp]
theorem TransverseFrame.changeFrame_trans (e e' e'' : TransverseFrame n P) :
    (e'.changeFrame e'').trans (e.changeFrame e') = e.changeFrame e'' := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  simp only [TransverseFrame.changeFrame, LinearIsometryEquiv.toLinearEquiv_trans,
    LinearEquiv.isometryOfInner_toLinearEquiv]
  rw [← LinearEquiv.trans_assoc, LinearEquiv.symm_trans_cancel_right]

/-- Choose orthonormal coordinates on the common orthogonal complement of a null vector
and a companion with nonzero Minkowski pairing, using TauCeti's
`TauCeti.exists_linearEquiv_inner_eq_of_posDef`. -/
noncomputable def TransverseFrame.ofNull (n P : Lorentz.Vector (d + 1)) (hn : ⟪n, n⟫ₘ = 0)
    (hnP : ⟪n, P⟫ₘ ≠ 0) : TransverseFrame n P := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hn' : minkowskiProduct.toBilinForm n n = 0 := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hn
  have hunit : IsUnit (minkowskiProduct.toBilinForm n P) := isUnit_iff_ne_zero.mpr hnP
  let L := lightConeBasisOfNull n P hn' hunit (isSymm_toBilinForm_minkowskiProduct.eq P n)
  let B := -(minkowskiProduct.toBilinForm.restrict L.transverse)
  have hdim :
      Module.finrank ℝ L.transverse = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using Nat.add_right_cancel L.finrank_transverse_minkowskiProduct_add_one_eq
  have hB (x y : L.transverse) :
      B x y = -⟪(x : Lorentz.Vector (d + 1)), (y : Lorentz.Vector (d + 1))⟫ₘ := by
    simp only [B, LinearMap.BilinForm.neg_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, ContinuousLinearMap.toBilinForm_apply]
  have hpos : B.toQuadraticMap.PosDef := by
    intro w hw
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hB]
    exact neg_pos.mpr (L.minkowskiProduct_self_neg_of_mem_transverse w.property
      (fun hw0 => hw (Subtype.ext hw0)))
  have hsymm : B.IsSymm := (isSymm_toBilinForm_minkowskiProduct.restrict L.transverse).neg
  have hex := TauCeti.exists_linearEquiv_inner_eq_of_posDef hdim hpos hsymm
  let φ := hex.choose
  have hφ := hex.choose_spec
  have htransverse :=
    transverse_lightConeBasisOfNull n P hn' hunit (isSymm_toBilinForm_minkowskiProduct.eq P n)
  refine ⟨φ.symm.trans (LinearEquiv.ofEq _ _ htransverse), ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.coe_ofEq_apply]
  have h := hφ (φ.symm x) (φ.symm y)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
  rw [hB] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- The Cartesian transverse frame of the nonzero light-front null direction and a
longitudinal momentum with nonzero plus component. -/
noncomputable def TransverseFrame.ofLightFront {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (b : ℝ) :
    TransverseFrame (LightFront.ofLightFront 0 c 0) (LightFront.ofLightFront a b 0) where
  toLinearEquiv := LightFront.lightFrontTransverseEquiv ha hc b
  minkowskiProduct_eq k l := by
    -- State the assigned equivalence explicitly to use the Cartesian computation lemma.
    change ⟪(LightFront.lightFrontTransverseEquiv ha hc b k : Lorentz.Vector 3),
      (LightFront.lightFrontTransverseEquiv ha hc b l : Lorentz.Vector 3)⟫ₘ = -⟪k, l⟫_ℝ
    simp only [LightFront.lightFrontTransverseEquiv_apply,
      LightFront.minkowskiProduct_ofLightFront_left, LightFront.transversePart_ofLightFront,
      zero_mul, zero_add, zero_sub]

/-- The Cartesian frame uses the standard light-front transverse linear equivalence. -/
@[simp]
theorem TransverseFrame.toLinearEquiv_ofLightFront {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (b : ℝ) :
    (TransverseFrame.ofLightFront ha hc b).toLinearEquiv =
      LightFront.lightFrontTransverseEquiv ha hc b := (rfl)

end EpsilonEridani
