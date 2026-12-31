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
For a fixed field pair and word, the map is linear in each of the colour and spin matrices. -/
def pairAnnihilationBilinear (w : List (Fin 3)) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] A :=
  Matrix.kroneckerBilinear.compr₂
    (pairContraction.flip ((w.map fun i ↦ relativeCovariantMomentum (DL i) (DR i)).prod
      (χdag ⊗ₜ[ℂ] ψ)))

private theorem pairAnnihilationBilinear_apply (w : List (Fin 3))
    (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag ψ w C S =
      pairContraction (C ⊗ₖ S) ((w.map fun i ↦ relativeCovariantMomentum (DL i) (DR i)).prod
        (χdag ⊗ₜ[ℂ] ψ)) := (rfl)

/-- The S-wave bilinear contracts the two fields directly with the colour and spin matrices. -/
theorem pairAnnihilationBilinear_nil (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag ψ [] C S =
      ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2,
        (C ⊗ₖ S) a b • (χdag a * ψ b) := by
  simp [pairAnnihilationBilinear_apply, pairContraction_tmul]

/-- The singlet-singlet S-wave bilinear contracts matching colour and spin components. -/
@[simp]
theorem pairAnnihilationBilinear_one_one_nil :
    pairAnnihilationBilinear DL DR χdag ψ [] 1 1 =
      ∑ a : Fin N × Fin 2, χdag a * ψ a := by
  classical
  rw [pairAnnihilationBilinear_nil, Matrix.one_kronecker_one]
  simp [Matrix.one_apply, ite_smul]

/-- Appending one derivative applies the rightmost momentum to the pair before the other
derivatives. The two terms retain the covariant actions on their respective fields. -/
theorem pairAnnihilationBilinear_concat (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) (i : Fin 3) :
    pairAnnihilationBilinear DL DR χdag ψ (w ++ [i]) C S =
      (-Complex.I / 2 : ℂ) •
        (pairAnnihilationBilinear DL DR χdag (DR i ψ) w C S -
          pairAnnihilationBilinear DL DR (DL i χdag) ψ w C S) := by
  simp [pairAnnihilationBilinear_apply, List.prod_append]

/-- The pair-annihilating bilinear is additive in the conjugate antiquark field. -/
theorem pairAnnihilationBilinear_add_antiquark (χ₁ χ₂ : PauliField N A)
    (w : List (Fin 3)) (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR (χ₁ + χ₂) ψ w C S =
      pairAnnihilationBilinear DL DR χ₁ ψ w C S +
        pairAnnihilationBilinear DL DR χ₂ ψ w C S := by
  simp only [pairAnnihilationBilinear_apply, TensorProduct.add_tmul, map_add]

/-- The pair-annihilating bilinear is complex homogeneous in the conjugate antiquark field. -/
theorem pairAnnihilationBilinear_smul_antiquark (z : ℂ)
    (w : List (Fin 3)) (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR (z • χdag) ψ w C S =
      z • pairAnnihilationBilinear DL DR χdag ψ w C S := by
  simp only [pairAnnihilationBilinear_apply, ← TensorProduct.smul_tmul', map_smul]

/-- A finite sum of conjugate antiquark fields gives a sum of the corresponding bilinears. -/
theorem pairAnnihilationBilinear_sum_antiquark {ι : Type*}
    (t : Finset ι) (χ : ι → PauliField N A)
    (w : List (Fin 3)) (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR (∑ j ∈ t, χ j) ψ w C S =
      ∑ j ∈ t, pairAnnihilationBilinear DL DR (χ j) ψ w C S := by
  simp only [pairAnnihilationBilinear_apply, TensorProduct.sum_tmul, map_sum]

/-- The pair-annihilating bilinear is additive in the quark field. -/
theorem pairAnnihilationBilinear_add_quark (ψ₁ ψ₂ : PauliField N A)
    (w : List (Fin 3)) (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag (ψ₁ + ψ₂) w C S =
      pairAnnihilationBilinear DL DR χdag ψ₁ w C S +
        pairAnnihilationBilinear DL DR χdag ψ₂ w C S := by
  simp only [pairAnnihilationBilinear_apply, TensorProduct.tmul_add, map_add]

/-- The pair-annihilating bilinear is complex homogeneous in the quark field. -/
theorem pairAnnihilationBilinear_smul_quark (z : ℂ)
    (w : List (Fin 3)) (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag (z • ψ) w C S =
      z • pairAnnihilationBilinear DL DR χdag ψ w C S := by
  simp only [pairAnnihilationBilinear_apply, TensorProduct.tmul_smul, map_smul]

/-- A finite sum of quark fields gives a sum of the corresponding bilinears. -/
theorem pairAnnihilationBilinear_sum_quark {ι : Type*}
    (t : Finset ι) (ψs : ι → PauliField N A)
    (w : List (Fin 3)) (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag (∑ j ∈ t, ψs j) w C S =
      ∑ j ∈ t, pairAnnihilationBilinear DL DR χdag (ψs j) w C S := by
  simp only [pairAnnihilationBilinear_apply, TensorProduct.tmul_sum, map_sum]

section FourFermion

variable [StarRing A]

/-- The local NRQCD annihilation operator in a colour-spin channel, with derivative words
`u` on the adjointed bilinear and `v` on the pair-annihilating bilinear. -/
def fourFermionAnnihilation (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) : A :=
  ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
    star (pairAnnihilationBilinear DL DR χdag ψ u (c.bilinearMatrix N a) (s.bilinearMatrix i)) *
      pairAnnihilationBilinear DL DR χdag ψ v (c.bilinearMatrix N a) (s.bilinearMatrix i)

/-- The annihilation operator contracts matching components of the two bilinears. -/
theorem fourFermionAnnihilation_def (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) :
    fourFermionAnnihilation DL DR χdag ψ c s u v =
      ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
        star (pairAnnihilationBilinear DL DR χdag ψ u
          (c.bilinearMatrix N a) (s.bilinearMatrix i)) *
          pairAnnihilationBilinear DL DR χdag ψ v (c.bilinearMatrix N a) (s.bilinearMatrix i) :=
  (rfl)

/-- In the `¹S₀` colour-singlet channel the annihilation operator is
`(χ† ψ)† (χ† ψ)`, with no multiplicity factor. -/
theorem fourFermionAnnihilation_singlet_singlet_nil :
    fourFermionAnnihilation DL DR χdag ψ .singlet .singlet [] [] =
      star (∑ a : Fin N × Fin 2, χdag a * ψ a) *
        (∑ a : Fin N × Fin 2, χdag a * ψ a) := by
  simp [fourFermionAnnihilation_def]

/-- The local NRQCD production operator in a colour-spin channel, linear in the out-state
insertion placed between the pair-annihilating bilinear and the adjointed bilinear.
The words `u` and `v` specify the derivative insertions on the left and right. -/
def fourFermionProduction (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) : A →ₗ[ℂ] A :=
  ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
    LinearMap.mulLeftRight ℂ
      (pairAnnihilationBilinear DL DR χdag ψ u (c.bilinearMatrix N a) (s.bilinearMatrix i),
        star (pairAnnihilationBilinear DL DR χdag ψ v
          (c.bilinearMatrix N a) (s.bilinearMatrix i)))

/-- The production operator contracts matching components with the insertion between them. -/
theorem fourFermionProduction_apply (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) (P : A) :
    fourFermionProduction DL DR χdag ψ c s u v P =
      ∑ a : c.BilinearIndex N, ∑ i : s.BilinearIndex,
        pairAnnihilationBilinear DL DR χdag ψ u (c.bilinearMatrix N a) (s.bilinearMatrix i) *
          P * star (pairAnnihilationBilinear DL DR χdag ψ v
            (c.bilinearMatrix N a) (s.bilinearMatrix i)) := by
  simp only [fourFermionProduction, LinearMap.sum_apply, LinearMap.mulLeftRight_apply]

/-- In the `¹S₀` colour-singlet channel the production operator is
`(χ† ψ) P (χ† ψ)†`, with no multiplicity factor. -/
theorem fourFermionProduction_singlet_singlet_nil (P : A) :
    fourFermionProduction DL DR χdag ψ .singlet .singlet [] [] P =
      (∑ a : Fin N × Fin 2, χdag a * ψ a) * P *
        star (∑ a : Fin N × Fin 2, χdag a * ψ a) := by
  simp [fourFermionProduction_apply]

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
    star (fourFermionProduction DL DR χdag ψ c s u v P) =
      fourFermionProduction DL DR χdag ψ c s v u (star P) := by
  simp [fourFermionProduction_apply, star_sum, star_mul, mul_assoc]

/-- In a star-ordered algebra, the annihilation operator with equal derivative words on
the two bilinears is nonnegative. -/
theorem fourFermionAnnihilation_self_nonneg [PartialOrder A] [StarOrderedRing A]
    (c : ColorChannel) (s : SpinChannel) (w : List (Fin 3)) :
    0 ≤ fourFermionAnnihilation DL DR χdag ψ c s w w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

/-- A nonnegative out-state insertion yields a nonnegative diagonal production operator. -/
theorem fourFermionProduction_self_nonneg [PartialOrder A] [StarOrderedRing A]
    (c : ColorChannel) (s : SpinChannel) {P : A} (hP : 0 ≤ P) (w : List (Fin 3)) :
    0 ≤ fourFermionProduction DL DR χdag ψ c s w w P := by
  rw [fourFermionProduction_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    star_right_conjugate_nonneg hP _

end FourFermion

end EpsilonEridani.QFT.Quarkonium
