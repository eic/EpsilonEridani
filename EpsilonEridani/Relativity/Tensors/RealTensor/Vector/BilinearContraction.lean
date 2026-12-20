/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Full contraction of Minkowski bilinear forms

The contraction of two covariant rank-two tensors raises both indices of one tensor with the
inverse Minkowski metric. In standard Lorentz coordinates this is a signed sum of products of
components. In particular, contraction with a rank-one tensor evaluates the other form on its
two defining vectors, and symmetric and alternating tensors have zero mutual contraction.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz Lorentz.Vector LinearMap LinearMap.BilinForm
open scoped Lorentz.Vector

variable {d : ℕ}

/-- The full contraction L_{μν} W^{μν} in signature (+, -, …, -),
as a bilinear form on the space of covariant rank-two tensors. -/
def minkowskiContract : LinearMap.BilinForm ℝ (LinearMap.BilinForm ℝ (Vector d)) :=
  ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
    (minkowskiMatrix i i * minkowskiMatrix j j) •
      linMulLin (applyₗ (basis j) ∘ₗ applyₗ (basis i)) (applyₗ (basis j) ∘ₗ applyₗ (basis i))

/-- Component formula in the standard Minkowski basis. -/
theorem _root_.LinearMap.BilinForm.minkowskiContract_apply
    (L W : LinearMap.BilinForm ℝ (Vector d)) :
    minkowskiContract L W = ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
      minkowskiMatrix i i * minkowskiMatrix j j *
        (L (basis i) (basis j) * W (basis i) (basis j)) := by
  simp [minkowskiContract]

/-- The contraction is symmetric in its two tensor arguments. -/
theorem isSymm_minkowskiContract :
    (minkowskiContract (d := d)).IsSymm := by
  constructor
  intro L W
  simp only [minkowskiContract_apply, mul_comm (L _ _) (W _ _)]

/-- Simultaneous transposition of both rank-two tensors preserves the full contraction. -/
@[simp] theorem _root_.LinearMap.BilinForm.minkowskiContract_flip_flip
    (L W : LinearMap.BilinForm ℝ (Vector d)) :
    minkowskiContract L.flip W.flip = minkowskiContract L W := by
  rw [minkowskiContract_apply, minkowskiContract_apply, Finset.sum_comm]
  simp only [LinearMap.BilinForm.flip_apply, mul_comm (minkowskiMatrix _ _) (minkowskiMatrix _ _)]

/-- Symmetric and alternating tensors have zero mutual contraction. -/
theorem minkowskiContract_eq_zero_of_isSymm_of_isAlt {L W : LinearMap.BilinForm ℝ (Vector d)}
    (hL : L.IsSymm) (hW : W.IsAlt) : minkowskiContract L W = 0 := by
  have h := minkowskiContract_flip_flip L W
  have hLf : L.flip = L := isSymm_iff_flip.mp hL
  have hWf : W.flip = -W := LinearMap.ext₂ fun v w => by
    simp only [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply]
    exact (hW.neg_eq v w).symm
  rw [hLf, hWf, LinearMap.BilinForm.neg_right (B₁ := minkowskiContract) L W] at h
  linarith

/-- Two-index contraction against the rank-one covariant tensor of a and b
recovers the value of the other form at (a, b). -/
@[simp] theorem _root_.LinearMap.BilinForm.minkowskiContract_linMulLin
    (W : LinearMap.BilinForm ℝ (Vector d)) (a b : Vector d) :
    minkowskiContract (linMulLin ((minkowskiProduct (d := d)).toBilinForm a)
      ((minkowskiProduct (d := d)).toBilinForm b)) W = W a b := by
  rw [minkowskiContract_apply]
  simp only [linMulLin_apply, ContinuousLinearMap.toBilinForm_apply]
  calc
    _ = ∑ i : Fin 1 ⊕ Fin d, minkowskiMatrix i i * (minkowskiProduct a (basis i) *
        ∑ j : Fin 1 ⊕ Fin d, minkowskiMatrix j j *
          (minkowskiProduct b (basis j) * W (basis i) (basis j))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = W a b := by
      have h (i : Fin 1 ⊕ Fin d) : ∑ j : Fin 1 ⊕ Fin d, minkowskiMatrix j j *
          (minkowskiProduct b (basis j) * W (basis i) (basis j)) = W (basis i) b := by
        simpa only [smul_eq_mul, LinearMap.BilinForm.flip_apply] using
          (sum_minkowskiMatrix_smul_minkowskiProduct_smul W.flip b (basis i))
      simp_rw [h]
      exact sum_minkowskiMatrix_smul_minkowskiProduct_smul W a b

/-- Contraction with the metric is the signed trace of the covariant tensor. -/
theorem _root_.LinearMap.BilinForm.minkowskiContract_minkowskiProduct
    (W : LinearMap.BilinForm ℝ (Vector d)) :
    minkowskiContract (minkowskiProduct (d := d)).toBilinForm W =
      ∑ i : Fin 1 ⊕ Fin d, minkowskiMatrix i i * W (basis i) (basis i) := by
  rw [minkowskiContract_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_basis_left, basis_apply,
    mul_ite, mul_one, mul_zero, mul_assoc]
  simp [← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag]

/-- The metric contracts with itself to the spacetime dimension. -/
@[simp] theorem minkowskiContract_minkowskiProduct_minkowskiProduct :
    minkowskiContract (minkowskiProduct (d := d)).toBilinForm
      (minkowskiProduct (d := d)).toBilinForm = (d : ℝ) + 1 := by
  rw [minkowskiContract_minkowskiProduct]
  simp [ContinuousLinearMap.toBilinForm_apply, basis_apply,
    minkowskiMatrix.η_apply_mul_η_apply_diag, add_comm]

end EpsilonEridani
