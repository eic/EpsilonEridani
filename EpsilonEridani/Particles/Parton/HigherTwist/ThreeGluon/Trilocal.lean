/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gauge-linked twist-three three-gluon operators

The two colour channels of the three-gluon light-cone matrix element are obtained by
transporting the field strengths to a common point, then contracting with the symmetric
or antisymmetric cubic colour tensor. The colour contractions follow Beppu, Koike, Tanaka
and Yoshida, Phys. Rev. D **82** (2010), 054005, equations (1)–(2), with explicit straight links.

A field component is a colour matrix with entries in a complex operator algebra. The
two orientations of the colour trace are realised by transposing the colour indices in
the second trace. The product of operators follows the same insertion order in both
terms. For generators with `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2` the weights are `dᵃᵇᶜ` and
`i fᵃᵇᶜ`. Overall Fourier and coupling factors belong to the momentum-space matrix
element.
-/

public section

namespace EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon

open Matrix

/-- The two cubic colour contractions of a three-gluon operator. -/
inductive ColorChannel
  /-- The symmetric tensor `dᵃᵇᶜ`. -/
  | symmetric
  /-- The antisymmetric tensor `i fᵃᵇᶜ`. -/
  | antisymmetric

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℂ A]

/-- Contract three colour matrices, with operator factors ordered `X, Y, Z`. -/
def ColorChannel.contract (c : ColorChannel) (X Y Z : Matrix ι ι A) : A :=
  match c with
  | .symmetric => (2 : ℂ) • ((X * Y * Z).trace + (Xᵀ * Yᵀ * Zᵀ).trace)
  | .antisymmetric => (2 : ℂ) • ((X * Y * Z).trace - (Xᵀ * Yᵀ * Zᵀ).trace)

/-- The symmetric colour contraction in terms of its two trace orientations. -/
theorem ColorChannel.symmetric_contract (X Y Z : Matrix ι ι A) :
    ColorChannel.symmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace + (Xᵀ * Yᵀ * Zᵀ).trace) := (rfl)

/-- The antisymmetric colour contraction in terms of its two trace orientations. -/
theorem ColorChannel.antisymmetric_contract (X Y Z : Matrix ι ι A) :
    ColorChannel.antisymmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace - (Xᵀ * Yᵀ * Zᵀ).trace) := (rfl)

private theorem trace_mul_mul_smulEntries (X Y Z : Matrix ι ι ℂ) (a b d : A) :
    (X.map (· • a) * Y.map (· • b) * Z.map (· • d)).trace =
      (X * Y * Z).trace • (a * b * d) := by
  have mul_entries (P Q : Matrix ι ι ℂ) (u v : A) :
      P.map (· • u) * Q.map (· • v) = (P * Q).map (· • (u * v)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, smul_mul_smul_comm, Finset.sum_smul]
  simp only [mul_entries, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Finset.sum_smul]

/-- On a product of scalar generator matrices and operator coefficients, the colour
weight multiplies the ordered product of the coefficients. -/
theorem ColorChannel.contract_smulEntries (c : ColorChannel) (X Y Z : Matrix ι ι ℂ)
    (a b d : A) :
    c.contract (X.map (· • a)) (Y.map (· • b)) (Z.map (· • d)) =
      c.contract X Y Z • (a * b * d) := by
  cases c <;> simp only [ColorChannel.contract, ← Matrix.transpose_map,
    trace_mul_mul_smulEntries, smul_eq_mul]
  · rw [← add_smul, ← mul_smul]
  · rw [← sub_smul, ← mul_smul]

private theorem trace_transpose_mul_mul (X Y Z : Matrix ι ι ℂ) :
    (Xᵀ * Yᵀ * Zᵀ).trace = (X * (Z * Y)).trace := by
  rw [← transpose_mul, ← transpose_mul, trace_transpose, trace_mul_cycle']

/-- For scalar colour matrices the symmetric channel uses the anticommutator of the
last two colour matrices. -/
theorem ColorChannel.symmetric_contract_eq_trace_add (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.symmetric.contract X Y Z = 2 * (X * (Y * Z + Z * Y)).trace := by
  rw [symmetric_contract, trace_transpose_mul_mul]
  simp only [mul_add, trace_add, mul_assoc, smul_eq_mul]

/-- For scalar colour matrices the antisymmetric channel uses the commutator of the
last two colour matrices. -/
theorem ColorChannel.antisymmetric_contract_eq_trace_sub (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.antisymmetric.contract X Y Z = 2 * (X * (Y * Z - Z * Y)).trace := by
  rw [antisymmetric_contract, trace_transpose_mul_mul]
  simp only [mul_sub, trace_sub, mul_assoc, smul_eq_mul]

private theorem transpose_scalar_mul (U : Matrix ι ι ℂ) (X : Matrix ι ι A) :
    (U.map (algebraMap ℂ A) * X)ᵀ = Xᵀ * Uᵀ.map (algebraMap ℂ A) := by
  ext i j
  simp only [transpose_apply, Matrix.mul_apply, Matrix.map_apply, Algebra.commutes]

private theorem transpose_mul_scalar (U : Matrix ι ι ℂ) (X : Matrix ι ι A) :
    (X * U.map (algebraMap ℂ A))ᵀ = Uᵀ.map (algebraMap ℂ A) * Xᵀ := by
  have h := congrArg Matrix.transpose (transpose_scalar_mul Uᵀ Xᵀ)
  simpa only [transpose_transpose, ← Matrix.transpose_map] using h.symm

private theorem trace_scalar_mul (U : Matrix ι ι ℂ) (X : Matrix ι ι A) :
    (U.map (algebraMap ℂ A) * X).trace = (X * U.map (algebraMap ℂ A)).trace := by
  rw [← trace_transpose (U.map (algebraMap ℂ A) * X), transpose_scalar_mul]
  exact trace_transpose_mul X (U.map (algebraMap ℂ A))

variable [DecidableEq ι]

/-- Conjugate an operator-valued colour matrix by an invertible scalar colour matrix. -/
def colorConj (U : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι A) : Matrix ι ι A :=
  (U.val.map (algebraMap ℂ A)) * X * (U.inv.map (algebraMap ℂ A))

/-- The scalar matrices in colour conjugation act by left and inverse right multiplication. -/
theorem colorConj_def (U : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι A) :
    colorConj U X = U.val.map (algebraMap ℂ A) * X * U.inv.map (algebraMap ℂ A) := (rfl)

/-- The identity colour matrix acts trivially. -/
@[simp]
theorem colorConj_one (X : Matrix ι ι A) : colorConj 1 X = X := by
  simp [colorConj, ← RingHom.mapMatrix_apply]

/-- Successive colour conjugations compose in the order of the scalar matrices. -/
theorem colorConj_mul (U V : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι A) :
    colorConj (U * V) X = colorConj U (colorConj V X) := by
  have hinv : (U * V).inv = V.inv * U.inv := congrArg Units.val (mul_inv_rev U V)
  simp only [colorConj, Units.val_mul, hinv, Matrix.map_mul, mul_assoc]

private theorem colorConj_mul_matrix (U : (Matrix ι ι ℂ)ˣ) (X Y : Matrix ι ι A) :
    colorConj U X * colorConj U Y = colorConj U (X * Y) := by
  simp only [colorConj, ← mul_assoc]
  rw [mul_assoc (_ * _) (U.inv.map _) (U.val.map _), ← Matrix.map_mul, U.inv_val]
  simp [← RingHom.mapMatrix_apply, mul_assoc]

private theorem trace_colorConj (U : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι A) :
    (colorConj U X).trace = X.trace := by
  rw [colorConj_def, mul_assoc, trace_scalar_mul, mul_assoc, ← Matrix.map_mul, U.inv_val]
  simp [← RingHom.mapMatrix_apply]

private theorem transpose_colorConj (U : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι A) :
    let V : (Matrix ι ι ℂ)ˣ :=
      ⟨U.invᵀ, U.valᵀ, by rw [← transpose_mul, U.val_inv, transpose_one],
        by rw [← transpose_mul, U.inv_val, transpose_one]⟩
    (colorConj U X)ᵀ = colorConj V Xᵀ := by
  simp only [colorConj, transpose_mul_scalar, transpose_scalar_mul, mul_assoc]

/-- Both contractions are invariant under simultaneous scalar colour conjugation. -/
theorem ColorChannel.contract_colorConj (c : ColorChannel) (U : (Matrix ι ι ℂ)ˣ)
    (X Y Z : Matrix ι ι A) :
    c.contract (colorConj U X) (colorConj U Y) (colorConj U Z) = c.contract X Y Z := by
  cases c <;> simp only [ColorChannel.contract, transpose_colorConj,
    colorConj_mul_matrix, trace_colorConj]

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G]

/-- The twist-three three-gluon operator with insertions at `x, y, z`. The two non-anchor
field strengths are parallel transported to `x` before the colour contraction. The field
arguments are the chosen `F^{+i}` components in insertion order. -/
def trilocal (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) : A :=
  c.contract (F₁ x) (colorConj (ρ (W x y)) (F₂ y)) (colorConj (ρ (W x z)) (F₃ z))

/-- Evaluation of the ordered operator in terms of the two straight link transports. -/
theorem trilocal_def (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (colorConj (ρ (W x y)) (F₂ y)) (colorConj (ρ (W x z)) (F₃ z)) := (rfl)

/-- The three-gluon operator is invariant under a simultaneous local gauge transformation
of the link and all three inserted fields. -/
theorem trilocal_gaugeLink_smul (c : ColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (Ω : V → G) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c (Ω • W) ρ (fun p ↦ colorConj (ρ (Ω p)) (F₁ p))
      (fun p ↦ colorConj (ρ (Ω p)) (F₂ p)) (fun p ↦ colorConj (ρ (Ω p)) (F₃ p)) x y z =
      trilocal c W ρ F₁ F₂ F₃ x y z := by
  simp only [trilocal, ← colorConj_mul, ← map_mul, TMD.GaugeLink.smul_apply, mul_assoc,
    inv_mul_cancel, mul_one]
  simp only [map_mul, colorConj_mul, c.contract_colorConj]

/-- On the line through the anchor in direction `n`, the gauge-linked operator reduces to
the direct colour contraction in axial gauge. For lightlike `n` this is light-cone gauge. -/
theorem trilocal_of_isAxialGauge (c : ColorChannel) {W : TMD.GaugeLink V G}
    (ρ : G →* (Matrix ι ι ℂ)ˣ) {n : V} (hW : W.IsAxialGauge n)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x : V) (s t : ℝ) :
    trilocal c W ρ F₁ F₂ F₃ x (x + s • n) (x + t • n) =
      c.contract (F₁ x) (F₂ (x + s • n)) (F₃ (x + t • n)) := by
  have h := TMD.GaugeLink.isAxialGauge_iff.mp hW
  simp [trilocal, h x s, h x t]

end EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon
