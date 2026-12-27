/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.StateSpace
public import Mathlib.Algebra.Order.Star.Basic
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

open scoped TensorProduct

namespace EpsilonEridani.QFT.Quarkonium

open Matrix PauliMatrix QCD.RepresentationColor.SUNGen

namespace ColorChannel

/-- Component indices for the identity or the generators in a colour bilinear. -/
abbrev BilinearIndex (N : ℕ) : ColorChannel → Type
  | singlet => Fin 1
  | octet => SUNIndex N

instance (N : ℕ) (c : ColorChannel) : Fintype (c.BilinearIndex N) :=
  match c with
  | singlet => inferInstanceAs (Fintype (Fin 1))
  | octet => inferInstanceAs (Fintype (SUNIndex N))

/-- The colour matrix in the channel bilinear in the standard generator normalization. -/
def bilinearMatrix (N : ℕ) : (c : ColorChannel) → c.BilinearIndex N →
    Matrix (Fin N) (Fin N) ℂ
  | singlet, _ => 1
  | octet, a => genM N a

@[simp]
theorem bilinearMatrix_singlet (N : ℕ) (a : singlet.BilinearIndex N) :
    singlet.bilinearMatrix N a = 1 := (rfl)

@[simp]
theorem bilinearMatrix_octet (N : ℕ) (a : octet.BilinearIndex N) :
    octet.bilinearMatrix N a = genM N a := (rfl)

/-- The colour matrix is in the image of the corresponding pair-channel projector. -/
@[simp]
theorem proj_bilinearMatrix (N : ℕ) (c : ColorChannel) (a : c.BilinearIndex N) :
    c.proj N (c.bilinearMatrix N a) = c.bilinearMatrix N a := by
  cases c with
  | singlet =>
    rw [proj_singlet, bilinearMatrix_singlet, colorSingletProj_apply_eq_self_iff]
    exact ⟨1, (one_smul ℂ _).symm⟩
  | octet =>
    rw [proj_octet, bilinearMatrix_octet, colorOctetProj_apply_eq_self_iff]
    exact trace_genM a

end ColorChannel

namespace SpinChannel

/-- Component indices for the identity or the Pauli matrices in a spin bilinear. -/
abbrev BilinearIndex : SpinChannel → Type
  | singlet => Fin 1
  | triplet => Fin 3

instance (s : SpinChannel) : Fintype s.BilinearIndex :=
  match s with
  | singlet => inferInstanceAs (Fintype (Fin 1))
  | triplet => inferInstanceAs (Fintype (Fin 3))

/-- The spin matrix in the channel bilinear. -/
def bilinearMatrix : (s : SpinChannel) → s.BilinearIndex → Matrix (Fin 2) (Fin 2) ℂ
  | singlet, _ => 1
  | triplet, i => pauliMatrix (Sum.inr i)

@[simp]
theorem bilinearMatrix_singlet (i : singlet.BilinearIndex) :
    singlet.bilinearMatrix i = 1 := (rfl)

@[simp]
theorem bilinearMatrix_triplet (i : triplet.BilinearIndex) :
    triplet.bilinearMatrix i = pauliMatrix (Sum.inr i) := (rfl)

/-- The spin matrices have the trace or traceless form prescribed by the spin channel. -/
@[simp]
theorem bilinearProj_bilinearMatrix (s : SpinChannel) (i : s.BilinearIndex) :
    s.bilinearProj (s.bilinearMatrix i) = s.bilinearMatrix i := by
  cases s with
  | singlet =>
    rw [bilinearProj_singlet, bilinearMatrix_singlet]
    exact tracePart_self (by simp) (by simp)
  | triplet =>
    rw [bilinearProj_triplet, bilinearMatrix_triplet]
    simp only [tracelessPart_apply, sub_eq_self, tracePart_apply, inv_one, one_mul]
    have htrace : (pauliMatrix (Sum.inr i)).trace = 0 := by
      fin_cases i
      · exact trace_σ1
      · exact trace_σ2
      · exact trace_σ3
    simp [htrace]

end SpinChannel

/-- The colour and Pauli spin components of a heavy field with entries in the operator algebra
`A`. For the left field in the annihilating bilinear these are the entries of `χ†`. -/
abbrev PauliField (N : ℕ) (A : Type*) := Fin N × Fin 2 → A

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The relative covariant momentum `(-i/2)(D_right - D_left)` on a pair of heavy fields.
The covariant actions of the connection are `DL` on the conjugate antiquark field
and `DR` on the quark field. -/
def relativeCovariantMomentum (DL DR : Module.End ℂ (PauliField N A)) :
    Module.End ℂ (PauliField N A ⊗[ℂ] PauliField N A) :=
  (-Complex.I / 2 : ℂ) • (DR.lTensor (PauliField N A) - DL.rTensor (PauliField N A))

/-- On a product of fields the relative momentum differentiates each field in turn. -/
theorem relativeCovariantMomentum_tmul (DL DR : Module.End ℂ (PauliField N A))
    (χdag ψ : PauliField N A) :
    relativeCovariantMomentum DL DR (χdag ⊗ₜ[ℂ] ψ) =
      (-Complex.I / 2 : ℂ) • (χdag ⊗ₜ[ℂ] DR ψ - DL χdag ⊗ₜ[ℂ] ψ) := by
  simp [relativeCovariantMomentum]

-- Contract the differentiated pair with the colour and spin matrices, with the left
-- field's entries multiplying on the left in A.
private def pairContraction (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    PauliField N A ⊗[ℂ] PauliField N A →ₗ[ℂ] A :=
  ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2,
    (C a.1 b.1 * S a.2 b.2) •
      (LinearMap.mul' ℂ A).comp (TensorProduct.map (LinearMap.proj a) (LinearMap.proj b))

private theorem pairContraction_tmul (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (χdag ψ : PauliField N A) :
    pairContraction C S (χdag ⊗ₜ[ℂ] ψ) =
      ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2,
        (C a.1 b.1 * S a.2 b.2) • (χdag a * ψ b) := by
  simp [pairContraction]

variable (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)

/-- A component of the pair-annihilating bilinear `χ† K ψ`, with spatial relative covariant
momenta inserted in the order of the word `w`. The empty word gives the local S-wave bilinear.
`C` and `S` act on the colour and spin indices, respectively. -/
def pairAnnihilationBilinear (C : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (w : List (Fin 3)) : A :=
  pairContraction C S ((w.map fun i ↦ relativeCovariantMomentum (DL i) (DR i)).prod
    (χdag ⊗ₜ[ℂ] ψ))

/-- The S-wave bilinear contracts the two fields directly with the colour and spin matrices. -/
theorem pairAnnihilationBilinear_nil (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairAnnihilationBilinear DL DR χdag ψ C S [] =
      ∑ a : Fin N × Fin 2, ∑ b : Fin N × Fin 2,
        (C a.1 b.1 * S a.2 b.2) • (χdag a * ψ b) := by
  simp [pairAnnihilationBilinear, pairContraction_tmul]

/-- The singlet-singlet S-wave bilinear contracts matching colour and spin components. -/
@[simp]
theorem pairAnnihilationBilinear_one_one_nil :
    pairAnnihilationBilinear DL DR χdag ψ 1 1 [] =
      ∑ a : Fin N × Fin 2, χdag a * ψ a := by
  classical
  rw [pairAnnihilationBilinear_nil]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, one_smul, zero_smul,
    ← ite_and]
  simp [and_comm, ← Prod.ext_iff]

/-- Appending one derivative applies the rightmost momentum to the pair before the other
derivatives. The two terms retain the covariant actions on their respective fields. -/
theorem pairAnnihilationBilinear_concat (C : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) (i : Fin 3) :
    pairAnnihilationBilinear DL DR χdag ψ C S (w ++ [i]) =
      (-Complex.I / 2 : ℂ) •
        (pairAnnihilationBilinear DL DR χdag (DR i ψ) C S w -
          pairAnnihilationBilinear DL DR (DL i χdag) ψ C S w) := by
  simp [pairAnnihilationBilinear, List.prod_append, relativeCovariantMomentum_tmul]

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

/-- A diagonal annihilation operator is a sum of adjoint squares. -/
theorem fourFermionAnnihilation_nonneg [PartialOrder A] [StarOrderedRing A]
    (c : ColorChannel) (s : SpinChannel) (w : List (Fin 3)) :
    0 ≤ fourFermionAnnihilation DL DR χdag ψ c s w w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

/-- A positive out-state insertion yields a positive diagonal production operator. -/
theorem fourFermionProduction_nonneg [PartialOrder A] [StarOrderedRing A]
    (c : ColorChannel) (s : SpinChannel) {P : A} (hP : 0 ≤ P) (w : List (Fin 3)) :
    0 ≤ fourFermionProduction DL DR χdag ψ c s P w w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ star_right_conjugate_nonneg hP _

end FourFermion

end EpsilonEridani.QFT.Quarkonium
