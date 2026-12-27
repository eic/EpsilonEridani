/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.StateSpace
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Local four-fermion operators in NRQCD

The bilinear `B = χ† K ψ` annihilates a heavy quark-antiquark pair. Its annihilation
operator is a sum of `B† B` over the channel components. The corresponding production
operator is a sum of `B P B†`, where `P` is the supplied insertion for the observed
out states. The definitions also allow different derivative words on the two bilinears.

The colour factors are the identity in the singlet and the generators `Tᵃ` of
`SUNGen.genM` in the octet, with `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2`. The spin factors are the
identity in the singlet and the three Pauli matrices in the triplet. The components
are summed without a spin or colour average.

Spatial relative covariant momenta act on the two fields before contraction. The
number of derivative insertions is the sum of the two word lengths. At positive
derivative order the spatial indices are available for angular momentum projections.
Velocity scaling of hadronic matrix elements requires additional information about
the state. The production formulas here use local bilinears with a supplied insertion.
The Wilson-line completion of colour-octet production is a separate construction.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive
annihilation and production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125,
Eqs. (2.10), (6.1) and (6.3), arXiv:hep-ph/9407339.
-/

public section

noncomputable section

open scoped Kronecker TensorProduct

namespace EpsilonEridani.QFT.Quarkonium

open Matrix

/-- The colour and Pauli spin components of a heavy field with entries in the operator algebra
`A`. For spatial derivatives, `A` can be an algebra of operator-valued functions of
position on which the derivatives act. For the left field in the annihilating bilinear the
entries are those of `χ†`. -/
abbrev PauliField (N : ℕ) (A : Type*) := Fin N × Fin 2 → A

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The relative covariant momentum `(-i/2)(D_right - D_left)` on a pair of heavy fields.
The caller supplies the linear endomorphisms `DL` and `DR`, intended to be the
covariant derivatives on the conjugate antiquark and quark fields, respectively. -/
def relativeCovariantMomentum (DL DR : Module.End ℂ (PauliField N A)) :
    Module.End ℂ (PauliField N A ⊗[ℂ] PauliField N A) :=
  (-Complex.I / 2 : ℂ) • PhyslibAlpha.Sl2.diagEnd (-DL) DR

/-- On a product of fields the relative momentum differentiates each field in turn. -/
@[simp]
theorem relativeCovariantMomentum_tmul (DL DR : Module.End ℂ (PauliField N A))
    (χdag ψ : PauliField N A) :
    relativeCovariantMomentum DL DR (χdag ⊗ₜ[ℂ] ψ) =
      (-Complex.I / 2 : ℂ) • (χdag ⊗ₜ[ℂ] DR ψ - DL χdag ⊗ₜ[ℂ] ψ) := by
  simp only [relativeCovariantMomentum, LinearMap.smul_apply, PhyslibAlpha.Sl2.diagEnd_tmul,
    LinearMap.neg_apply, TensorProduct.neg_tmul, sub_eq_add_neg, add_comm]

-- Contract the differentiated pair with its coefficient matrix, with the left
-- field's entries multiplying on the left in A.
private def pairContraction :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ →ₗ[ℂ]
      (PauliField N A ⊗[ℂ] PauliField N A →ₗ[ℂ] A) where
  toFun K := ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2,
    K a b • (LinearMap.mul' ℂ A).comp
      (TensorProduct.map (LinearMap.proj a) (LinearMap.proj b))
  map_add' K L := by simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z K := by simp [Matrix.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

private theorem pairContraction_tmul (K : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)
    (χdag ψ : PauliField N A) :
    pairContraction K (χdag ⊗ₜ[ℂ] ψ) =
      ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2, K a b • (χdag a * ψ b) := by
  simp [pairContraction]

variable (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)

/-- A component of the pair-annihilating bilinear `χ† K ψ`, with spatial relative covariant
momenta inserted in the order of the word `w`. The empty word gives the local S-wave bilinear.
`C` and `S` act on the colour and spin indices, respectively. -/
def pairAnnihilationBilinear (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (w : List (Fin 3)) : A :=
  pairContraction (C ⊗ₖ S) ((w.map fun i ↦ relativeCovariantMomentum (DL i) (DR i)).prod
    (χdag ⊗ₜ[ℂ] ψ))

/-- The S-wave bilinear contracts the two fields directly with the colour and spin matrices. -/
theorem pairAnnihilationBilinear_nil (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag ψ C S [] =
      ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2,
        (C ⊗ₖ S) a b • (χdag a * ψ b) := by
  simp [pairAnnihilationBilinear, pairContraction_tmul]

/-- The singlet-singlet S-wave bilinear contracts matching colour and spin components. -/
@[simp]
theorem pairAnnihilationBilinear_one_one_nil :
    pairAnnihilationBilinear DL DR χdag ψ 1 1 [] =
      ∑ a : Fin N × Fin 2, χdag a * ψ a := by
  classical
  rw [pairAnnihilationBilinear_nil, Matrix.one_kronecker_one]
  simp [Matrix.one_apply, ite_smul]

/-- Appending one derivative applies the rightmost momentum to the pair before the other
derivatives. The two terms retain the covariant actions on their respective fields. -/
theorem pairAnnihilationBilinear_concat (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) (i : Fin 3) :
    pairAnnihilationBilinear DL DR χdag ψ C S (w ++ [i]) =
      (-Complex.I / 2 : ℂ) •
        (pairAnnihilationBilinear DL DR χdag (DR i ψ) C S w -
          pairAnnihilationBilinear DL DR (DL i χdag) ψ C S w) := by
  simp [pairAnnihilationBilinear, List.prod_append]

/-- The pair-annihilating bilinear is additive in its colour matrix. -/
theorem pairAnnihilationBilinear_add_left (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) :
    pairAnnihilationBilinear DL DR χdag ψ (C₁ + C₂) S w =
      pairAnnihilationBilinear DL DR χdag ψ C₁ S w +
        pairAnnihilationBilinear DL DR χdag ψ C₂ S w := by
  simp [pairAnnihilationBilinear, Matrix.add_kronecker]

/-- The pair-annihilating bilinear is complex homogeneous in its colour matrix. -/
theorem pairAnnihilationBilinear_smul_left (z : ℂ) (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) :
    pairAnnihilationBilinear DL DR χdag ψ (z • C) S w =
      z • pairAnnihilationBilinear DL DR χdag ψ C S w := by
  simp [pairAnnihilationBilinear, Matrix.smul_kronecker]

/-- A finite sum of colour matrices gives a sum of the corresponding bilinears. -/
theorem pairAnnihilationBilinear_sum_left {ι : Type*} (t : Finset ι)
    (C : ι → Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) :
    pairAnnihilationBilinear DL DR χdag ψ (∑ j ∈ t, C j) S w =
      ∑ j ∈ t, pairAnnihilationBilinear DL DR χdag ψ (C j) S w := by
  have h : (∑ j ∈ t, C j) ⊗ₖ S = ∑ j ∈ t, C j ⊗ₖ S :=
    map_sum ((Matrix.kroneckerBilinear (R := ℂ)).flip S) C t
  simp [pairAnnihilationBilinear, h]

/-- The pair-annihilating bilinear is additive in its spin matrix. -/
theorem pairAnnihilationBilinear_add_right (C : Matrix (Fin N) (Fin N) ℂ)
    (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) :
    pairAnnihilationBilinear DL DR χdag ψ C (S₁ + S₂) w =
      pairAnnihilationBilinear DL DR χdag ψ C S₁ w +
        pairAnnihilationBilinear DL DR χdag ψ C S₂ w := by
  simp [pairAnnihilationBilinear, Matrix.kronecker_add]

/-- The pair-annihilating bilinear is complex homogeneous in its spin matrix. -/
theorem pairAnnihilationBilinear_smul_right (z : ℂ) (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) :
    pairAnnihilationBilinear DL DR χdag ψ C (z • S) w =
      z • pairAnnihilationBilinear DL DR χdag ψ C S w := by
  simp [pairAnnihilationBilinear, Matrix.kronecker_smul]

/-- A finite sum of spin matrices gives a sum of the corresponding bilinears. -/
theorem pairAnnihilationBilinear_sum_right {ι : Type*} (t : Finset ι)
    (C : Matrix (Fin N) (Fin N) ℂ) (S : ι → Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) :
    pairAnnihilationBilinear DL DR χdag ψ C (∑ j ∈ t, S j) w =
      ∑ j ∈ t, pairAnnihilationBilinear DL DR χdag ψ C (S j) w := by
  have h : C ⊗ₖ (∑ j ∈ t, S j) = ∑ j ∈ t, C ⊗ₖ S j :=
    map_sum (Matrix.kroneckerBilinear (R := ℂ) C) S t
  simp [pairAnnihilationBilinear, h]

section FourFermion

variable [StarRing A]

/-- The local NRQCD annihilation operator in a colour-spin channel, with derivative words
`u` on the adjointed bilinear and `v` on the pair-annihilating bilinear. -/
def fourFermionAnnihilation (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) : A :=
  ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
    star (pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) u) *
      pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) v

/-- The annihilation operator contracts matching components of the two bilinears. -/
theorem fourFermionAnnihilation_def (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) :
    fourFermionAnnihilation DL DR χdag ψ c s u v =
      ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
        star (pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) u) *
          pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) v :=
  (rfl)

/-- In the `¹S₀` colour-singlet channel the annihilation operator is
`(χ† ψ)† (χ† ψ)`, with no multiplicity factor. -/
theorem fourFermionAnnihilation_singlet_singlet_nil :
    fourFermionAnnihilation DL DR χdag ψ .singlet .singlet [] [] =
      star (∑ a : Fin N × Fin 2, χdag a * ψ a) *
        (∑ a : Fin N × Fin 2, χdag a * ψ a) := by
  simp [fourFermionAnnihilation_def]

/-- The local NRQCD production operator in a colour-spin channel, with the out-state
insertion `P` between the pair-annihilating bilinear and the adjointed bilinear.
The words `u` and `v` specify the derivative insertions on the left and right. -/
def fourFermionProduction (c : ColorChannel) (s : SpinChannel) (P : A)
    (u v : List (Fin 3)) : A :=
  ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
    pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) u * P *
      star (pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) v)

/-- The production operator contracts matching components with the insertion between them. -/
theorem fourFermionProduction_def (c : ColorChannel) (s : SpinChannel) (P : A)
    (u v : List (Fin 3)) :
    fourFermionProduction DL DR χdag ψ c s P u v =
      ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
        pairAnnihilationBilinear DL DR χdag ψ (c.bilinearMatrix N a) (s.bilinearMatrix i) u *
          P * star (pairAnnihilationBilinear DL DR χdag ψ
            (c.bilinearMatrix N a) (s.bilinearMatrix i) v) := (rfl)

/-- A zero out-state insertion gives a zero production operator. -/
@[simp]
theorem fourFermionProduction_zero (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) :
    fourFermionProduction DL DR χdag ψ c s 0 u v = 0 := by
  simp [fourFermionProduction_def]

/-- The production operator is additive in its out-state insertion. -/
theorem fourFermionProduction_add (c : ColorChannel) (s : SpinChannel) (P Q : A)
    (u v : List (Fin 3)) :
    fourFermionProduction DL DR χdag ψ c s (P + Q) u v =
      fourFermionProduction DL DR χdag ψ c s P u v +
        fourFermionProduction DL DR χdag ψ c s Q u v := by
  simp [fourFermionProduction_def, mul_add, add_mul, Finset.sum_add_distrib]

/-- The production operator is complex homogeneous in its out-state insertion. -/
theorem fourFermionProduction_smul (c : ColorChannel) (s : SpinChannel) (z : ℂ) (P : A)
    (u v : List (Fin 3)) :
    fourFermionProduction DL DR χdag ψ c s (z • P) u v =
      z • fourFermionProduction DL DR χdag ψ c s P u v := by
  simp only [fourFermionProduction_def, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

/-- A finite sum of out-state insertions gives a sum of the corresponding production operators. -/
theorem fourFermionProduction_sum (c : ColorChannel) (s : SpinChannel)
    {ι : Type*} (t : Finset ι) (P : ι → A) (u v : List (Fin 3)) :
    fourFermionProduction DL DR χdag ψ c s (∑ j ∈ t, P j) u v =
      ∑ j ∈ t, fourFermionProduction DL DR χdag ψ c s (P j) u v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => simp [Finset.sum_insert, hj, fourFermionProduction_add, ih]

/-- In the `¹S₀` colour-singlet channel the production operator is
`(χ† ψ) P (χ† ψ)†`, with no multiplicity factor. -/
theorem fourFermionProduction_singlet_singlet_nil (P : A) :
    fourFermionProduction DL DR χdag ψ .singlet .singlet P [] [] =
      (∑ a : Fin N × Fin 2, χdag a * ψ a) * P *
        star (∑ a : Fin N × Fin 2, χdag a * ψ a) := by
  simp [fourFermionProduction_def]

/-- Taking the adjoint exchanges the derivative words of an annihilation operator. -/
@[simp]
theorem star_fourFermionAnnihilation (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) :
    star (fourFermionAnnihilation DL DR χdag ψ c s u v) =
      fourFermionAnnihilation DL DR χdag ψ c s v u := by
  simp [fourFermionAnnihilation, star_sum, star_mul]

/-- Taking the adjoint exchanges the derivative words and adjoints the production insertion. -/
@[simp]
theorem star_fourFermionProduction (c : ColorChannel) (s : SpinChannel) (P : A)
    (u v : List (Fin 3)) :
    star (fourFermionProduction DL DR χdag ψ c s P u v) =
      fourFermionProduction DL DR χdag ψ c s (star P) v u := by
  simp [fourFermionProduction, star_sum, star_mul, mul_assoc]

/-- In a star-ordered algebra, the annihilation operator with equal derivative words on
the two bilinears is nonnegative. -/
theorem fourFermionAnnihilation_nonneg [PartialOrder A] [StarOrderedRing A]
    (c : ColorChannel) (s : SpinChannel) (w : List (Fin 3)) :
    0 ≤ fourFermionAnnihilation DL DR χdag ψ c s w w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

/-- A nonnegative out-state insertion yields a nonnegative diagonal production operator. -/
theorem fourFermionProduction_nonneg [PartialOrder A] [StarOrderedRing A]
    (c : ColorChannel) (s : SpinChannel) {P : A} (hP : 0 ≤ P) (w : List (Fin 3)) :
    0 ≤ fourFermionProduction DL DR χdag ψ c s P w w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ star_right_conjugate_nonneg hP _

end FourFermion

end EpsilonEridani.QFT.Quarkonium
