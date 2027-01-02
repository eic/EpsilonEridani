/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.AlgebraMapConj
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace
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
classical links. Staple links are realized with a finite light-cone cutoff `Λ` along `n`.
The operator accepts arbitrary insertion points and matrix-valued fields.
The twist-three application takes the insertions on a common lightlike line and chooses
the `F^{+i}` components. When the collinear links are trivial in axial gauge,
`trilocal_eq_contract_of_isAxialGauge` gives the link-free QCD colour contraction.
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
  deriving DecidableEq, Fintype

variable {ι A : Type*} [Fintype ι]

section Contract

variable [NonUnitalNonAssocRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]

/-- The trilinear colour contraction `2 (Tr(XYZ) ± Tr(XᵀYᵀZᵀ))` uses the plus sign in the
symmetric channel and the minus sign in the antisymmetric channel. The factor of 2 gives the
weights `dᵃᵇᶜ` and `i fᵃᵇᶜ` for generators normalized by `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2`. -/
def ColorChannel.contract (c : ColorChannel) :
    Matrix ι ι A →ₗ[ℂ] Matrix ι ι A →ₗ[ℂ] Matrix ι ι A →ₗ[ℂ] A :=
  let forward := LinearMap.traceTrilinearMap (ι := ι) (A := A) (R := ℂ)
    LinearMap.id LinearMap.id LinearMap.id
  let transposeMap := (Matrix.transposeLinearEquiv ι ι ℂ A).toLinearMap
  let transposed := LinearMap.traceTrilinearMap transposeMap transposeMap transposeMap
  match c with
  | .symmetric => (2 : ℂ) • (forward + transposed)
  | .antisymmetric => (2 : ℂ) • (forward + (-1 : ℂ) • transposed)

/-- The symmetric colour contraction in terms of its two trace orientations. -/
@[simp]
theorem ColorChannel.contract_symmetric (X Y Z : Matrix ι ι A) :
    ColorChannel.symmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace + (Xᵀ * Yᵀ * Zᵀ).trace) := by
  simp [contract]

/-- The antisymmetric colour contraction in terms of its two trace orientations. -/
@[simp]
theorem ColorChannel.contract_antisymmetric (X Y Z : Matrix ι ι A) :
    ColorChannel.antisymmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace - (Xᵀ * Yᵀ * Zᵀ).trace) := by
  simp [contract, sub_eq_add_neg]

-- Prefer the transpose laws over expanding the two trace orientations.
/-- Transposing all three matrices preserves the symmetric colour contraction. -/
@[simp high]
theorem ColorChannel.contract_symmetric_transpose (X Y Z : Matrix ι ι A) :
    ColorChannel.symmetric.contract Xᵀ Yᵀ Zᵀ = ColorChannel.symmetric.contract X Y Z := by
  simp only [contract_symmetric, transpose_transpose, add_comm]

/-- Transposing all three matrices negates the antisymmetric colour contraction. -/
@[simp high]
theorem ColorChannel.contract_antisymmetric_transpose (X Y Z : Matrix ι ι A) :
    ColorChannel.antisymmetric.contract Xᵀ Yᵀ Zᵀ = -ColorChannel.antisymmetric.contract X Y Z := by
  simp only [contract_antisymmetric, transpose_transpose, ← smul_neg, neg_sub]

end Contract

variable [Ring A] [Algebra ℂ A]

/-- On a product of complex-valued generator matrices and operator coefficients, the colour
weight multiplies the ordered product of the coefficients. -/
@[simp]
theorem ColorChannel.contract_map_smul (c : ColorChannel) (X Y Z : Matrix ι ι ℂ)
    (a b d : A) :
    c.contract (X.map (· • a)) (Y.map (· • b)) (Z.map (· • d)) =
      c.contract X Y Z • (a * b * d) := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric, ← Matrix.transpose_map,
    trace_map_smul_mul_map_smul_mul_map_smul, smul_eq_mul]
  · rw [← add_smul, ← mul_smul]
  · rw [← sub_smul, ← mul_smul]

/-- For complex-valued colour matrices the symmetric channel uses the anticommutator of the
last two colour matrices. -/
theorem ColorChannel.contract_symmetric_eq_two_mul_trace_mul_add (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.symmetric.contract X Y Z = 2 * (X * (Y * Z + Z * Y)).trace := by
  rw [contract_symmetric, Matrix.mul_assoc Xᵀ, ← transpose_mul Z Y, trace_transpose_mul]
  simp only [mul_add, trace_add, mul_assoc, smul_eq_mul]

/-- For complex-valued colour matrices the antisymmetric channel uses the commutator of the
last two colour matrices. -/
theorem ColorChannel.contract_antisymmetric_eq_two_mul_trace_mul_sub (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.antisymmetric.contract X Y Z = 2 * (X * (Y * Z - Z * Y)).trace := by
  rw [contract_antisymmetric, Matrix.mul_assoc Xᵀ, ← transpose_mul Z Y, trace_transpose_mul]
  simp only [mul_sub, trace_sub, mul_assoc, smul_eq_mul]

/-- Exchanging the last two complex colour matrices preserves the symmetric contraction. -/
theorem ColorChannel.contract_symmetric_swap (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.symmetric.contract X Z Y = ColorChannel.symmetric.contract X Y Z := by
  simp only [contract_symmetric_eq_two_mul_trace_mul_add, add_comm (Z * Y)]

/-- Exchanging the last two complex colour matrices negates the antisymmetric contraction. -/
theorem ColorChannel.contract_antisymmetric_swap (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.antisymmetric.contract X Z Y = -ColorChannel.antisymmetric.contract X Y Z := by
  simp only [contract_antisymmetric_eq_two_mul_trace_mul_sub, ← mul_neg, ← trace_neg, neg_sub]

/-- Cyclically permuting three complex colour matrices preserves either contraction. -/
theorem ColorChannel.contract_cyclic (c : ColorChannel) (X Y Z : Matrix ι ι ℂ) :
    c.contract X Y Z = c.contract Y Z X := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric,
    trace_mul_cycle Y Z X, trace_mul_cycle Yᵀ Zᵀ Xᵀ]

variable [DecidableEq ι]

/-- Both contractions are invariant under simultaneous conjugation by an invertible complex
colour matrix. -/
@[simp↓]
theorem ColorChannel.contract_conjAlgAutOfAlgebraMap (c : ColorChannel) (U : (Matrix ι ι ℂ)ˣ)
    (X Y Z : Matrix ι ι A) :
    c.contract (conjAlgAutOfAlgebraMap ℂ U X) (conjAlgAutOfAlgebraMap ℂ U Y)
      (conjAlgAutOfAlgebraMap ℂ U Z) = c.contract X Y Z := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric,
    transpose_conjAlgAutOfAlgebraMap, ← map_mul (conjAlgAutOfAlgebraMap ℂ U),
    ← map_mul (conjAlgAutOfAlgebraMap ℂ (GeneralLinearGroup.inverseTranspose U)),
    trace_conjAlgAutOfAlgebraMap]

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G]

/-- Gauge-linked trilocal colour contraction of three matrix-valued fields at `x, y, z`.
The external classical (c-number) gauge link `W` acts through `ρ` to transport the second and
third fields to `x` along `L₁` and `L₂`, respectively. Staple legs extend along `n` or `-n`
with finite light-cone cutoff `Λ`. Straight paths are independent of `n` and `Λ`.
In the twist-three application the insertions lie on a lightlike line and the fields are
`F^{+i}` components. For trivial
collinear links, `trilocal_eq_contract_of_isAxialGauge` gives the link-free contraction.
The operator is complex-linear in each field. -/
def trilocal (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) :
    (V → Matrix ι ι A) →ₗ[ℂ] (V → Matrix ι ι A) →ₗ[ℂ] (V → Matrix ι ι A) →ₗ[ℂ]
      (V → V → V → A) := by
  let transport (L : TMD.LinkPath) (x p : V) : (V → Matrix ι ι A) →ₗ[ℂ] Matrix ι ι A :=
    (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L.cutoffPath n Λ x p)))).toLinearMap.comp
      (LinearMap.proj p)
  refine LinearMap.mk₂ ℂ (fun F₁ F₂ ↦
    LinearMap.pi fun x ↦ LinearMap.pi fun y ↦ LinearMap.pi fun z ↦
      (c.contract (F₁ x) (transport L₁ x y F₂)).comp (transport L₂ x z)) ?_ ?_ ?_ ?_
  · intro F₁ F₁' F₂
    ext F₃ x y z
    simp
  · intro r F₁ F₂
    ext F₃ x y z
    simp
  · intro F₁ F₂ F₂'
    ext F₃ x y z
    simp
  · intro r F₁ F₂
    ext F₃ x y z
    simp

-- Prefer the gauge-transformation and straight-path rules before expanding the link transports.
/-- The trilocal contraction with its two realized link transports. -/
@[simp 50]
theorem trilocal_apply (c : ColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L₁.cutoffPath n Λ x y))) (F₂ y))
        (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L₂.cutoffPath n Λ x z))) (F₃ z)) := by
  simp only [trilocal, LinearMap.mk₂_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, AlgEquiv.toLinearMap_apply]

-- Simplify gauge transformations before evaluating straight links.
/-- With two straight paths the operator uses the direct links from the insertion points. -/
@[simp low]
theorem trilocal_straight (c : ColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ .straight .straight n Λ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (conjAlgAutOfAlgebraMap ℂ (ρ (W x y)) (F₂ y))
        (conjAlgAutOfAlgebraMap ℂ (ρ (W x z)) (F₃ z)) := by
  simp [trilocal_apply]

/-- For collinear insertions in the path direction, both links reduce to straight links. -/
theorem trilocal_of_sub_mem_span_singleton (c : ColorChannel)
    (W : TMD.GaugeLink V G) (ρ : G →* (Matrix ι ι ℂ)ˣ) (L₁ L₂ : TMD.LinkPath)
    (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V)
    (hy : y - x ∈ ℝ ∙ n) (hz : z - x ∈ ℝ ∙ n) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z =
      trilocal c W ρ .straight .straight n Λ F₁ F₂ F₃ x y z := by
  rw [trilocal_straight, trilocal_apply,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₁ hy,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₂ hz]

/-- The three-gluon operator is invariant under a simultaneous local gauge transformation
of the link and all three inserted fields. -/
@[simp↓]
theorem trilocal_gaugeLink_smul (c : ColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) (Ω : V → G)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c (Ω • W) ρ L₁ L₂ n Λ
      (fun p ↦ conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) (F₁ p))
      (fun p ↦ conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) (F₂ p))
      (fun p ↦ conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) (F₃ p)) x y z =
      trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z := by
  have transport (L : TMD.LinkPath) (p : V) (X : Matrix ι ι A) :
      conjAlgAutOfAlgebraMap ℂ (ρ ((Ω • W).pathLink (L.cutoffPath n Λ x p)))
          (conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) X) =
        conjAlgAutOfAlgebraMap ℂ (ρ (Ω x))
          (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L.cutoffPath n Λ x p))) X) := by
    simp only [TMD.LinkPath.pathLink_cutoffPath_smul, ← AlgEquiv.mul_apply,
      ← map_mul, inv_mul_cancel_right]
  simp only [trilocal_apply, transport, ColorChannel.contract_conjAlgAutOfAlgebraMap]

/-- On the line through the anchor in direction `n`, the gauge-linked operator reduces to
the direct colour contraction in axial gauge. For lightlike `n` this is light-cone gauge. -/
theorem trilocal_eq_contract_of_isAxialGauge (c : ColorChannel) {W : TMD.GaugeLink V G}
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (L₁ L₂ : TMD.LinkPath) {n : V} (hW : W.IsAxialGauge n)
    (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V)
    (hy : y - x ∈ ℝ ∙ n) (hz : z - x ∈ ℝ ∙ n) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z = c.contract (F₁ x) (F₂ y) (F₃ z) := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
  rw [trilocal_of_sub_mem_span_singleton c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z hy hz,
    trilocal_straight, hW.apply_eq_one_of_sub_eq_smul hs.symm,
    hW.apply_eq_one_of_sub_eq_smul ht.symm]
  simp

end EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon
