/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.AlgebraMapConj
public import EpsilonEridani.Particles.Parton.TMD.LinkPath

/-!
# Gauge-linked twist-three three-gluon operators

The two colour channels of the three-gluon operator are obtained by transporting the
fields to a common point along two chosen paths, then contracting with the symmetric
or antisymmetric cubic colour tensor. The colour contractions follow Beppu, Koike, Tanaka
and Yoshida, Phys. Rev. D **82** (2010), 054005, equations (1)–(2).

The field components are colour matrices with entries in a complex operator algebra.
The two orientations of the colour trace preserve the insertion order of the operators.
For generators with `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2` the weights are `dᵃᵇᶜ` and `i fᵃᵇᶜ`.

The transport uses an external classical (c-number) gauge link `W` acting through the
complex colour representation `ρ`. This models the transport of the QCD operator with
classical links. The operator accepts arbitrary insertion points and matrix-valued fields.
The twist-three application takes the insertions on a common lightlike line and chooses
the `F^{+i}` components. When the collinear links are trivial in axial gauge,
`trilocal_of_isAxialGauge` gives the link-free QCD colour contraction.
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

/-- On a product of complex-valued generator matrices and operator coefficients, the colour
weight multiplies the ordered product of the coefficients. -/
theorem ColorChannel.contract_map_smul (c : ColorChannel) (X Y Z : Matrix ι ι ℂ)
    (a b d : A) :
    c.contract (X.map (· • a)) (Y.map (· • b)) (Z.map (· • d)) =
      c.contract X Y Z • (a * b * d) := by
  cases c <;> simp only [ColorChannel.contract, ← Matrix.transpose_map,
    trace_mul_mul_map_smul, smul_eq_mul]
  · rw [← add_smul, ← mul_smul]
  · rw [← sub_smul, ← mul_smul]

/-- For complex-valued colour matrices the symmetric channel uses the anticommutator of the
last two colour matrices. -/
theorem ColorChannel.symmetric_contract_eq_trace_add (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.symmetric.contract X Y Z = 2 * (X * (Y * Z + Z * Y)).trace := by
  rw [symmetric_contract, trace_transpose_mul_mul]
  simp only [mul_add, trace_add, mul_assoc, smul_eq_mul]

/-- For complex-valued colour matrices the antisymmetric channel uses the commutator of the
last two colour matrices. -/
theorem ColorChannel.antisymmetric_contract_eq_trace_sub (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.antisymmetric.contract X Y Z = 2 * (X * (Y * Z - Z * Y)).trace := by
  rw [antisymmetric_contract, trace_transpose_mul_mul]
  simp only [mul_sub, trace_sub, mul_assoc, smul_eq_mul]

/-- The colour contraction vanishes when the first input is zero. -/
@[simp]
theorem ColorChannel.contract_zero_left (c : ColorChannel) (Y Z : Matrix ι ι A) :
    c.contract 0 Y Z = 0 := by
  cases c <;> simp [ColorChannel.contract]

/-- The colour contraction is additive in the first input. -/
@[simp]
theorem ColorChannel.contract_add_left (c : ColorChannel)
    (X X' Y Z : Matrix ι ι A) :
    c.contract (X + X') Y Z = c.contract X Y Z + c.contract X' Y Z := by
  cases c <;> simp [ColorChannel.contract, add_mul, add_add_add_comm, add_sub_add_comm]

/-- The colour contraction is homogeneous in the first input. -/
@[simp]
theorem ColorChannel.contract_smul_left (c : ColorChannel) (r : ℂ)
    (X Y Z : Matrix ι ι A) :
    c.contract (r • X) Y Z = r • c.contract X Y Z := by
  cases c <;> simp only [ColorChannel.contract, transpose_smul, Matrix.smul_mul,
    trace_smul, ← smul_add, ← smul_sub, smul_comm (2 : ℂ) r]

/-- The colour contraction vanishes when the second input is zero. -/
@[simp]
theorem ColorChannel.contract_zero_middle (c : ColorChannel) (X Z : Matrix ι ι A) :
    c.contract X 0 Z = 0 := by
  cases c <;> simp [ColorChannel.contract]

/-- The colour contraction is additive in the second input. -/
@[simp]
theorem ColorChannel.contract_add_middle (c : ColorChannel)
    (X Y Y' Z : Matrix ι ι A) :
    c.contract X (Y + Y') Z = c.contract X Y Z + c.contract X Y' Z := by
  cases c <;> simp [ColorChannel.contract, add_mul, mul_add, add_add_add_comm, add_sub_add_comm]

/-- The colour contraction is homogeneous in the second input. -/
@[simp]
theorem ColorChannel.contract_smul_middle (c : ColorChannel) (r : ℂ)
    (X Y Z : Matrix ι ι A) :
    c.contract X (r • Y) Z = r • c.contract X Y Z := by
  cases c <;> simp only [ColorChannel.contract, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, ← smul_add, ← smul_sub, smul_comm (2 : ℂ) r]

/-- The colour contraction vanishes when the third input is zero. -/
@[simp]
theorem ColorChannel.contract_zero_right (c : ColorChannel) (X Y : Matrix ι ι A) :
    c.contract X Y 0 = 0 := by
  cases c <;> simp [ColorChannel.contract]

/-- The colour contraction is additive in the third input. -/
@[simp]
theorem ColorChannel.contract_add_right (c : ColorChannel)
    (X Y Z Z' : Matrix ι ι A) :
    c.contract X Y (Z + Z') = c.contract X Y Z + c.contract X Y Z' := by
  cases c <;> simp [ColorChannel.contract, mul_add, add_add_add_comm, add_sub_add_comm]

/-- The colour contraction is homogeneous in the third input. -/
@[simp]
theorem ColorChannel.contract_smul_right (c : ColorChannel) (r : ℂ)
    (X Y Z : Matrix ι ι A) :
    c.contract X Y (r • Z) = r • c.contract X Y Z := by
  cases c <;> simp only [ColorChannel.contract, transpose_smul, Matrix.mul_smul,
    trace_smul, ← smul_add, ← smul_sub, smul_comm (2 : ℂ) r]

variable [DecidableEq ι]

/-- Both contractions are invariant under simultaneous conjugation by an invertible complex
colour matrix. -/
@[simp]
theorem ColorChannel.contract_conjLinearOfAlgebraMap (c : ColorChannel) (U : (Matrix ι ι ℂ)ˣ)
    (X Y Z : Matrix ι ι A) :
    c.contract (conjLinearOfAlgebraMap ℂ U X) (conjLinearOfAlgebraMap ℂ U Y)
      (conjLinearOfAlgebraMap ℂ U Z) = c.contract X Y Z := by
  cases c <;> simp only [ColorChannel.contract, transpose_conjLinearOfAlgebraMap,
    ← conjLinearOfAlgebraMap_mul, trace_conjLinearOfAlgebraMap]

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G]

/-- Gauge-linked trilocal colour contraction of three matrix-valued fields at `x, y, z`.
The external classical (c-number) gauge link `W` acts through `ρ` to transport the second and
third fields to `x` along `L₁` and `L₂`, respectively. In the twist-three application the
insertions lie on a lightlike line and the fields are `F^{+i}` components. For trivial
collinear links, `trilocal_of_isAxialGauge` gives the link-free contraction. -/
def trilocal (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) : A :=
  c.contract (F₁ x) (conjLinearOfAlgebraMap ℂ (ρ (W.pathLink (L₁.cutoffPath n Λ x y))) (F₂ y))
    (conjLinearOfAlgebraMap ℂ (ρ (W.pathLink (L₂.cutoffPath n Λ x z))) (F₃ z))

/-- The trilocal contraction with its two realized link transports. -/
theorem trilocal_def (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (conjLinearOfAlgebraMap ℂ (ρ (W.pathLink (L₁.cutoffPath n Λ x y))) (F₂ y))
        (conjLinearOfAlgebraMap ℂ (ρ (W.pathLink (L₂.cutoffPath n Λ x z))) (F₃ z)) := (rfl)

/-- With two straight paths the operator uses the direct links from the insertion points. -/
theorem trilocal_straight (c : ColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ .straight .straight n Λ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (conjLinearOfAlgebraMap ℂ (ρ (W x y)) (F₂ y))
        (conjLinearOfAlgebraMap ℂ (ρ (W x z)) (F₃ z)) := by
  simp [trilocal]

/-- For collinear insertions in the path direction, both links reduce to straight links. -/
theorem trilocal_eq_straight_of_sub_mem_span_singleton (c : ColorChannel)
    (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ) (L₁ L₂ : TMD.LinkPath)
    (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V)
    (hy : y - x ∈ ℝ ∙ n) (hz : z - x ∈ ℝ ∙ n) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z =
      trilocal c W ρ .straight .straight n Λ F₁ F₂ F₃ x y z := by
  rw [trilocal_straight, trilocal_def,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₁ hy,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₂ hz]

/-- The three-gluon operator is invariant under a simultaneous local gauge transformation
of the link and all three inserted fields. -/
@[simp]
theorem trilocal_gaugeLink_smul (c : ColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) (Ω : V → G)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c (Ω • W) ρ L₁ L₂ n Λ
      (fun p ↦ conjLinearOfAlgebraMap ℂ (ρ (Ω p)) (F₁ p))
      (fun p ↦ conjLinearOfAlgebraMap ℂ (ρ (Ω p)) (F₂ p))
      (fun p ↦ conjLinearOfAlgebraMap ℂ (ρ (Ω p)) (F₃ p)) x y z =
      trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z := by
  let σ : G →* Module.End ℂ (Matrix ι ι A) := (conjLinearOfAlgebraMap ℂ).comp ρ
  have transport (L : TMD.LinkPath) (p : V) (X : Matrix ι ι A) :
      σ ((Ω • W).pathLink (L.cutoffPath n Λ x p)) (σ (Ω p) X) =
        σ (Ω x) (σ (W.pathLink (L.cutoffPath n Λ x p)) X) := by
    rw [TMD.LinkPath.pathLink_cutoffPath_smul, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel_right, map_mul, mul_apply_eq_comp]
  change c.contract (σ (Ω x) (F₁ x))
    (σ ((Ω • W).pathLink (L₁.cutoffPath n Λ x y)) (σ (Ω y) (F₂ y)))
    (σ ((Ω • W).pathLink (L₂.cutoffPath n Λ x z)) (σ (Ω z) (F₃ z))) = _
  rw [transport, transport, trilocal_def]
  exact c.contract_conjLinearOfAlgebraMap _ _ _ _

/-- On the line through the anchor in direction `n`, the gauge-linked operator reduces to
the direct colour contraction in axial gauge. For lightlike `n` this is light-cone gauge. -/
theorem trilocal_of_isAxialGauge (c : ColorChannel) {W : TMD.GaugeLink V G}
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (L₁ L₂ : TMD.LinkPath) {n : V} (hW : W.IsAxialGauge n)
    (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x : V) (s t : ℝ) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x (x + s • n) (x + t • n) =
      c.contract (F₁ x) (F₂ (x + s • n)) (F₃ (x + t • n)) := by
  have h := TMD.GaugeLink.isAxialGauge_iff.mp hW
  rw [trilocal_eq_straight_of_sub_mem_span_singleton, trilocal_straight, h x s, h x t]
  · simp
  · simpa only [add_sub_cancel_left] using Submodule.smul_mem (ℝ ∙ n) s
      (Submodule.mem_span_singleton_self n)
  · simpa only [add_sub_cancel_left] using Submodule.smul_mem (ℝ ∙ n) t
      (Submodule.mem_span_singleton_self n)

variable (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
  (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ)

/-- The trilocal contraction vanishes when the first field is zero. -/
@[simp]
theorem trilocal_zero_left (F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ 0 F₂ F₃ x y z = 0 := by
  simp [trilocal]

/-- The trilocal contraction is additive in the first field. -/
@[simp]
theorem trilocal_add_left (F₁ F₁' F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ (F₁ + F₁') F₂ F₃ x y z =
      trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z +
        trilocal c W ρ L₁ L₂ n Λ F₁' F₂ F₃ x y z := by
  simp [trilocal]

/-- The trilocal contraction is homogeneous in the first field. -/
@[simp]
theorem trilocal_smul_left (r : ℂ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ (r • F₁) F₂ F₃ x y z =
      r • trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z := by
  simp [trilocal]

/-- The trilocal contraction vanishes when the second field is zero. -/
@[simp]
theorem trilocal_zero_middle (F₁ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ 0 F₃ x y z = 0 := by
  simp [trilocal]

/-- The trilocal contraction is additive in the second field. -/
@[simp]
theorem trilocal_add_middle (F₁ F₂ F₂' F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ (F₂ + F₂') F₃ x y z =
      trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z +
        trilocal c W ρ L₁ L₂ n Λ F₁ F₂' F₃ x y z := by
  simp [trilocal]

/-- The trilocal contraction is homogeneous in the second field. -/
@[simp]
theorem trilocal_smul_middle (r : ℂ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ (r • F₂) F₃ x y z =
      r • trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z := by
  simp [trilocal]

/-- The trilocal contraction vanishes when the third field is zero. -/
@[simp]
theorem trilocal_zero_right (F₁ F₂ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ 0 x y z = 0 := by
  simp [trilocal]

/-- The trilocal contraction is additive in the third field. -/
@[simp]
theorem trilocal_add_right (F₁ F₂ F₃ F₃' : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ (F₃ + F₃') x y z =
      trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z +
        trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃' x y z := by
  simp [trilocal]

/-- The trilocal contraction is homogeneous in the third field. -/
@[simp]
theorem trilocal_smul_right (r : ℂ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ (r • F₃) x y z =
      r • trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z := by
  simp [trilocal]

end EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon
