/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.QuantumNumbers
public import EpsilonEridani.QFT.Quarkonium.NRQCD.StateSpace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Physlib.Relativity.CliffordAlgebra

/-!
# Parity and charge conjugation of a quark-antiquark pair, from the field transformations

`EpsilonEridani.QFT.Quarkonium.NRQCD.QuantumNumbers` takes the parity `P = (-1)^(L+1)` and the
charge-conjugation eigenvalue `C = (-1)^(L+S)` of a quark-antiquark pair in the state `²ˢ⁺¹L_J`
as the definition of `QuantumNumbers.qqbar`. This module derives both signs from the way parity
and charge conjugation transform the Dirac field, through the bilinears `ψ† Γ χ` that create the
pair.

The field operators live in a complex `⋆`-algebra `A` of operators on the state space, and a
unitary symmetry acts on them by a `⋆`-algebra homomorphism `θ : A →⋆ₐ[ℂ] A`. The heavy-quark
Dirac field is a family `Ψ : X → Fin 4 → A` of operators indexed by a position `x : X` and a
Dirac index in the Dirac representation, whose gamma matrices are Physlib's `spaceTime.γ0`, ...,
`spaceTime.γ3`. As in NRQCD, the upper components are the
Pauli field `ψ` annihilating a heavy quark (`DiracField.quarkField`) and the lower components the
Pauli field `χ` creating a heavy antiquark (`DiracField.antiquarkField`). The operator
`ψ†(x) Γ χ(y)` (`DiracField.pairCreation`), with a spin matrix `Γ`, creates a quark at `x` and an
antiquark at `y`; a pair with spin-orbital wave function `Φ` is created by
`∑ ψ†(x) Φ(x, y) χ(y)` (`DiracField.pairOperator`).

The two symmetries are taken in their standard form, up to a phase `η` with `|η| = 1`:

* parity, `Ψ(x) ↦ η γ⁰ Ψ(ρ x)` for the spatial reflection `ρ`;
* charge conjugation, `Ψ(x) ↦ η (-i γ²) Ψ*(x)`, where `Ψ*` is the component-wise adjoint.

The phase drops out of every bilinear. From these laws:

* parity maps `ψ ↦ η ψ ∘ ρ` and `χ ↦ -η χ ∘ ρ`, because `γ⁰ = diag(1, 1, -1, -1)`, so the quark
  and antiquark have opposite intrinsic parities and `ψ†(x) Γ χ(y) ↦ -ψ†(ρ x) Γ χ(ρ y)`;
* charge conjugation maps `ψ ↦ η (-i σ²) χ*` and `χ ↦ η (i σ²) ψ*`, read off the off-diagonal
  blocks `±σ²` of `γ²`; since `χ` and `ψ†` anticommute, `ψ†(x) Γ χ(y) ↦ ψ†(y) (adj Γ) χ(x)`:
  the quark and antiquark positions are exchanged and the spin matrix is replaced by its
  adjugate `adj Γ = σ² Γᵀ σ²`.

The spin matrices split into the singlet channel of the multiples of `1` (the bilinear `ψ† χ`)
and the triplet channel of the traceless matrices (the bilinears `ψ† σⁱ χ`), with projectors
`SpinChannel.bilinearProj` given by the trace part and the traceless part
(`Matrix.tracePart 1`, `Matrix.tracelessPart 1`). The adjugate is `+1` on the singlet and `-1` on
the triplet, that is `(-1)^S`; this single sign combines the spin-exchange factor `(-1)^(S+1)` and
the sign from anticommuting the two fermion fields. A spin-orbital wave function of orbital parity
`(-1)^L`, under the reflection of both positions for `P` and under their exchange for `C` (for a
relative wave function `φ(x - y)` both say `φ(-r) = (-1)^L φ(r)`), therefore has
`P = (-1)^(L+1)` and `C = (-1)^(L+S)` (`DiracField.map_pairOperator_eq_qqbar`).

The anticommutation of `χ` with `ψ†` is the only part of the canonical anticommutation relations
that is used, and it is a hypothesis of the charge-conjugation results. Any further label of the
field, such as colour, can be carried by the index `x`; charge conjugation does not move it, so
the charge-conjugation results apply as stated to a pair whose wave function in those labels is
symmetric under the exchange, such as a colour-singlet pair.

## Main definitions

* `DiracField.quarkField`, `DiracField.antiquarkField`: the Pauli fields `ψ` and `χ`.
* `DiracField.pairCreation Ψ x y`: the linear map `Γ ↦ ψ†(x) Γ χ(y)`.
* `DiracField.pairOperator Ψ s Φ`: the operator creating a pair with wave function `Φ`.
* `SpinChannel.bilinearProj`: the spin-channel projectors on the matrices `Γ`.

## Main results

* `DiracField.map_pairCreation_of_parity`: `P (ψ†(x) Γ χ(y)) = -ψ†(ρ x) Γ χ(ρ y)`.
* `DiracField.map_pairCreation_of_chargeConj`: `C (ψ†(x) Γ χ(y)) = ψ†(y) (adj Γ) χ(x)`.
* `SpinChannel.adjugate_bilinearProj`: the adjugate is `(-1)^S` on the spin channel `S`.
* `DiracField.map_pairOperator_of_parity`, `DiracField.map_pairOperator_of_chargeConj`: the
  eigenvalues `(-1)^(L+1)` and `(-1)^(L+S)`.
* `DiracField.map_pairOperator_eq_qqbar`: they are the `P` and `C` of
  `QuantumNumbers.qqbar L S J`.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Section 3.6.
* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, arXiv:hep-ph/9407339, Section II.
-/

public section

noncomputable section

open Matrix Complex

namespace EpsilonEridani.QFT.Quarkonium

variable {A X : Type*}

namespace DiracField

variable (Ψ : X → Fin 4 → A)

/-- The Pauli field `ψ` annihilating a heavy quark: the upper components of the Dirac field `Ψ`
in the Dirac representation. -/
def quarkField (x : X) (a : Fin 2) : A := Ψ x (Fin.castAdd 2 a)

/-- The Pauli field `χ` creating a heavy antiquark: the lower components of the Dirac field `Ψ`
in the Dirac representation. -/
def antiquarkField (x : X) (b : Fin 2) : A := Ψ x (Fin.natAdd 2 b)

theorem quarkField_def (x : X) (a : Fin 2) : quarkField Ψ x a = Ψ x (Fin.castAdd 2 a) := (rfl)

theorem antiquarkField_def (x : X) (b : Fin 2) :
    antiquarkField Ψ x b = Ψ x (Fin.natAdd 2 b) := (rfl)

variable [Ring A] [StarRing A] [Algebra ℂ A]

/-- The bilinear `ψ†(x) Γ χ(y)`, creating a quark at `x` and an antiquark at `y` with spin
matrix `Γ`, as a linear map in `Γ`. -/
def pairCreation (x y : X) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] A where
  toFun Γ := ∑ a, ∑ b, Γ a b • (star (quarkField Ψ x a) * antiquarkField Ψ y b)
  map_add' Γ Γ' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c Γ := by simp [mul_smul]

theorem pairCreation_apply (x y : X) (Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    pairCreation Ψ x y Γ =
      ∑ a, ∑ b, Γ a b • (star (quarkField Ψ x a) * antiquarkField Ψ y b) := (rfl)

variable {Ψ}

/-! ### Parity -/

section Parity

variable {θ : A →⋆ₐ[ℂ] A} {ρ : X → X} {η : ℂ}

/-- Parity `Ψ(x) ↦ η γ⁰ Ψ(ρ x)` maps the quark field `ψ(x)` to `η ψ(ρ x)`. -/
theorem map_quarkField_of_parity
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, spaceTime.γ0 α β • Ψ (ρ x) β) (x : X) (a : Fin 2) :
    θ (quarkField Ψ x a) = η • quarkField Ψ (ρ x) a := by
  fin_cases a <;> simp [quarkField, hθ, spaceTime.γ0_eq_matrix, Fin.sum_univ_four]

/-- Parity `Ψ(x) ↦ η γ⁰ Ψ(ρ x)` maps the antiquark field `χ(x)` to `-η χ(ρ x)`: the antiquark
has the opposite intrinsic parity. -/
theorem map_antiquarkField_of_parity
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, spaceTime.γ0 α β • Ψ (ρ x) β) (x : X) (b : Fin 2) :
    θ (antiquarkField Ψ x b) = -(η • antiquarkField Ψ (ρ x) b) := by
  fin_cases b <;> simp [antiquarkField, hθ, spaceTime.γ0_eq_matrix, Fin.sum_univ_four]

variable [StarModule ℂ A] in
/-- Parity `Ψ(x) ↦ η γ⁰ Ψ(ρ x)`, with `|η| = 1`, maps `ψ†(x) Γ χ(y)` to `-ψ†(ρ x) Γ χ(ρ y)`. -/
theorem map_pairCreation_of_parity (hη : star η * η = 1)
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, spaceTime.γ0 α β • Ψ (ρ x) β) (x y : X)
    (Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    θ (pairCreation Ψ x y Γ) = -pairCreation Ψ (ρ x) (ρ y) Γ := by
  simp only [pairCreation_apply, map_sum, map_smul, map_mul, map_star,
    map_quarkField_of_parity hθ, map_antiquarkField_of_parity hθ, star_smul, smul_mul_smul_comm,
    hη, mul_neg, smul_neg, one_smul, Finset.sum_neg_distrib]

end Parity

/-! ### Charge conjugation -/

section ChargeConjugation

variable {θ : A →⋆ₐ[ℂ] A} {η : ℂ}

/-- Charge conjugation `Ψ ↦ η (-i γ²) Ψ*` maps the quark field `ψ` to `η (-i σ²) χ*`. -/
theorem map_quarkField_of_chargeConj
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, (-I * spaceTime.γ2 α β) • star (Ψ x β)) (x : X)
    (a : Fin 2) :
    θ (quarkField Ψ x a) =
      η • ∑ c, (-I • PauliMatrix.pauliMatrix (.inr 1)) a c • star (antiquarkField Ψ x c) := by
  fin_cases a <;>
    simp [quarkField, antiquarkField, hθ, spaceTime.γ2_eq_matrix, Fin.sum_univ_four,
      PauliMatrix.pauliMatrix]

/-- Charge conjugation `Ψ ↦ η (-i γ²) Ψ*` maps the antiquark field `χ` to `η (i σ²) ψ*`. -/
theorem map_antiquarkField_of_chargeConj
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, (-I * spaceTime.γ2 α β) • star (Ψ x β)) (x : X)
    (b : Fin 2) :
    θ (antiquarkField Ψ x b) =
      η • ∑ d, (I • PauliMatrix.pauliMatrix (.inr 1)) b d • star (quarkField Ψ x d) := by
  fin_cases b <;>
    simp [quarkField, antiquarkField, hθ, spaceTime.γ2_eq_matrix, Fin.sum_univ_four,
      PauliMatrix.pauliMatrix]

variable [StarModule ℂ A] in
/-- Charge conjugation `Ψ ↦ η (-i γ²) Ψ*`, with `|η| = 1`, maps `ψ†(x) Γ χ(y)` to
`ψ†(y) (adj Γ) χ(x)`, provided `χ` anticommutes with `ψ†`: it exchanges the positions of the
quark and the antiquark and replaces the spin matrix by its adjugate `σ² Γᵀ σ²`. -/
theorem map_pairCreation_of_chargeConj (hη : star η * η = 1)
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, (-I * spaceTime.γ2 α β) • star (Ψ x β))
    (hanti : ∀ x y a b, antiquarkField Ψ x b * star (quarkField Ψ y a) =
      -(star (quarkField Ψ y a) * antiquarkField Ψ x b))
    (x y : X) (Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    θ (pairCreation Ψ x y Γ) = pairCreation Ψ y x Γ.adjugate := by
  simp only [pairCreation_apply, map_sum, map_smul, map_mul, map_star,
    map_quarkField_of_chargeConj hθ, map_antiquarkField_of_chargeConj hθ]
  simp only [PauliMatrix.pauliMatrix, Matrix.smul_apply, of_apply, cons_val', cons_val_fin_one,
    smul_eq_mul, neg_mul, neg_smul, Finset.sum_neg_distrib, Fin.sum_univ_two, Fin.isValue,
    cons_val_zero, cons_val_one, neg_add_rev, smul_add, smul_neg, star_add, star_neg, star_smul,
    RCLike.star_def, star_mul', conj_I, star_star, neg_neg, mul_zero, zero_smul, smul_zero, mul_neg,
    I_mul_I, one_smul, zero_add, Algebra.mul_smul_comm, add_zero, map_neg, map_zero,
    Algebra.smul_mul_assoc, hanti, adjugate_fin_two]
  have h : η * (starRingEnd ℂ) η = 1 := by rw [mul_comm]; exact hη
  match_scalars <;> simp [h]

end ChargeConjugation

end DiracField

/-! ### The spin channels of the bilinears -/

namespace SpinChannel

/-- The projector onto a spin channel of the spin matrices `Γ` of the bilinears `ψ† Γ χ`: the
trace part `(Tr Γ / 2) • 1` for the singlet, whose bilinear is `ψ† χ`, and the traceless part for
the triplet, whose bilinears are `ψ† σⁱ χ`. -/
def bilinearProj : SpinChannel → Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  | singlet => tracePart 1
  | triplet => tracelessPart 1

@[simp]
theorem bilinearProj_singlet : bilinearProj singlet = tracePart 1 := (rfl)

@[simp]
theorem bilinearProj_triplet : bilinearProj triplet = tracelessPart 1 := (rfl)

/-- The spin projectors on bilinear matrices are complete orthogonal idempotents: the family
`![tracePart 1, tracelessPart 1]`, reindexed by `SpinChannel`. -/
theorem completeOrthogonalIdempotents_bilinearProj :
    CompleteOrthogonalIdempotents bilinearProj := by
  have h : bilinearProj = ![tracePart 1, tracelessPart 1] ∘ equivFinTwo := by
    ext1 s
    cases s <;> simp
  rw [h]
  exact (CompleteOrthogonalIdempotents.equiv equivFinTwo).2
    completeOrthogonalIdempotents_tracePart_tracelessPart

/-- A bilinear matrix lies in the spin-singlet channel exactly when it is a multiple of `1`. -/
theorem bilinearProj_singlet_apply_eq_self_iff {Γ : Matrix (Fin 2) (Fin 2) ℂ} :
    bilinearProj singlet Γ = Γ ↔ ∃ c : ℂ, c • 1 = Γ :=
  tracePart_eq_self_iff (by simp) (by simp)

/-- A bilinear matrix lies in the spin-triplet channel exactly when it is traceless. -/
theorem bilinearProj_triplet_apply_eq_self_iff {Γ : Matrix (Fin 2) (Fin 2) ℂ} :
    bilinearProj triplet Γ = Γ ↔ Γ.trace = 0 := by
  rw [bilinearProj_triplet, tracelessPart_eq_self_iff (by simp), inv_one, one_mul]

/-- The adjugate `σ² Γᵀ σ²` of a bilinear matrix, which is how charge conjugation acts on it, is
`(-1)^S` on the spin channel of total spin `S`. -/
theorem adjugate_bilinearProj (s : SpinChannel) (Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    (bilinearProj s Γ).adjugate = (-1 : ℂ) ^ s.spin • bilinearProj s Γ := by
  cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [tracelessPart_apply, tracePart_apply, adjugate_fin_two, trace_fin_two] <;> ring

end SpinChannel

/-! ### The eigenvalues of a pair state -/

namespace DiracField

variable [Ring A] [StarRing A] [Algebra ℂ A] (Ψ : X → Fin 4 → A)

/-- The operator `∑_{(x, y) ∈ s} ψ†(x) Φ(x, y) χ(y)` creating a quark-antiquark pair with the
spin-orbital wave function `Φ`, supported on a finite set `s` of quark and antiquark
positions. -/
def pairOperator (s : Finset (X × X)) (Φ : X × X → Matrix (Fin 2) (Fin 2) ℂ) : A :=
  ∑ p ∈ s, pairCreation Ψ p.1 p.2 (Φ p)

theorem pairOperator_def (s : Finset (X × X)) (Φ : X × X → Matrix (Fin 2) (Fin 2) ℂ) :
    pairOperator Ψ s Φ = ∑ p ∈ s, pairCreation Ψ p.1 p.2 (Φ p) := (rfl)

variable {Ψ} [StarModule ℂ A] {s : Finset (X × X)} {Φ : X × X → Matrix (Fin 2) (Fin 2) ℂ}
  {L : ℕ}

/-- A pair whose wave function has orbital parity `(-1)^L` under the reflection `ρ` of both
positions has parity `(-1)^(L+1)`. -/
theorem map_pairOperator_of_parity {θ : A →⋆ₐ[ℂ] A} {ρ : X → X} {η : ℂ}
    (hη : star η * η = 1)
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, spaceTime.γ0 α β • Ψ (ρ x) β) (hρ : Function.Involutive ρ)
    (hs : ∀ p ∈ s, (ρ p.1, ρ p.2) ∈ s) (hΦ : ∀ p ∈ s, Φ (ρ p.1, ρ p.2) = (-1 : ℂ) ^ L • Φ p) :
    θ (pairOperator Ψ s Φ) = (-1 : ℂ) ^ (L + 1) • pairOperator Ψ s Φ := by
  -- Reindex the sum by the reflection, which is an involution of `s`.
  have : ∑ p ∈ s, pairCreation Ψ (ρ p.1) (ρ p.2) (Φ p) =
      ∑ p ∈ s, pairCreation Ψ p.1 p.2 (Φ (ρ p.1, ρ p.2)) :=
    Finset.sum_nbij' (fun p => (ρ p.1, ρ p.2)) (fun p => (ρ p.1, ρ p.2)) hs hs
      (fun p _ => by simp [hρ _]) (fun p _ => by simp [hρ _]) (fun p _ => by simp [hρ _])
  rw [pairOperator_def, map_sum]
  simp only [map_pairCreation_of_parity hη hθ, Finset.sum_neg_distrib, this]
  rw [Finset.sum_congr rfl fun p hp => by rw [hΦ p hp, map_smul], ← Finset.smul_sum, pow_succ,
    mul_neg_one, neg_smul]

/-- A pair in the spin channel `c` whose wave function has orbital parity `(-1)^L` under the
exchange of the two positions has charge-conjugation eigenvalue `(-1)^(L+S)`. -/
theorem map_pairOperator_of_chargeConj {θ : A →⋆ₐ[ℂ] A} {η : ℂ} {c : SpinChannel}
    (hη : star η * η = 1)
    (hθ : ∀ x α, θ (Ψ x α) = η • ∑ β, (-I * spaceTime.γ2 α β) • star (Ψ x β))
    (hanti : ∀ x y a b, antiquarkField Ψ x b * star (quarkField Ψ y a) =
      -(star (quarkField Ψ y a) * antiquarkField Ψ x b))
    (hs : ∀ p ∈ s, p.swap ∈ s) (hΦ : ∀ p ∈ s, Φ p.swap = (-1 : ℂ) ^ L • Φ p)
    (hc : ∀ p ∈ s, c.bilinearProj (Φ p) = Φ p) :
    θ (pairOperator Ψ s Φ) = (-1 : ℂ) ^ (L + c.spin) • pairOperator Ψ s Φ := by
  -- Reindex the sum by the exchange of the two positions.
  have : ∑ p ∈ s, pairCreation Ψ p.2 p.1 (Φ p).adjugate =
      ∑ p ∈ s, pairCreation Ψ p.1 p.2 (Φ p.swap).adjugate :=
    Finset.sum_nbij' Prod.swap Prod.swap hs hs (fun p _ => rfl) (fun p _ => rfl)
      (fun p _ => rfl)
  rw [pairOperator_def, map_sum]
  simp only [map_pairCreation_of_chargeConj hη hθ hanti, this]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hΦ p hp, adjugate_smul, ← hc p hp, SpinChannel.adjugate_bilinearProj, hc p hp, smul_smul,
    map_smul, pow_add]
  simp

/-- The parity and charge-conjugation eigenvalues of a pair in the spin channel `c` with orbital
parity `(-1)^L` are the `P` and `C` of `QuantumNumbers.qqbar L S J`, for every `J`: the sign
formulas defining `QuantumNumbers.qqbar` follow from the field transformations. -/
theorem map_pairOperator_eq_qqbar {θP θC : A →⋆ₐ[ℂ] A} {ρ : X → X} {ηP ηC : ℂ}
    {c : SpinChannel} (J : ℕ) (hηP : star ηP * ηP = 1)
    (hθP : ∀ x α, θP (Ψ x α) = ηP • ∑ β, spaceTime.γ0 α β • Ψ (ρ x) β)
    (hρ : Function.Involutive ρ) (hsP : ∀ p ∈ s, (ρ p.1, ρ p.2) ∈ s)
    (hΦP : ∀ p ∈ s, Φ (ρ p.1, ρ p.2) = (-1 : ℂ) ^ L • Φ p) (hηC : star ηC * ηC = 1)
    (hθC : ∀ x α, θC (Ψ x α) = ηC • ∑ β, (-I * spaceTime.γ2 α β) • star (Ψ x β))
    (hanti : ∀ x y a b, antiquarkField Ψ x b * star (quarkField Ψ y a) =
      -(star (quarkField Ψ y a) * antiquarkField Ψ x b))
    (hsC : ∀ p ∈ s, p.swap ∈ s) (hΦC : ∀ p ∈ s, Φ p.swap = (-1 : ℂ) ^ L • Φ p)
    (hc : ∀ p ∈ s, c.bilinearProj (Φ p) = Φ p) :
    θP (pairOperator Ψ s Φ) =
        (((QuantumNumbers.qqbar L c.spin J).P : ℤ) : ℂ) • pairOperator Ψ s Φ ∧
      θC (pairOperator Ψ s Φ) =
        (((QuantumNumbers.qqbar L c.spin J).C : ℤ) : ℂ) • pairOperator Ψ s Φ := by
  refine ⟨?_, ?_⟩
  · rw [map_pairOperator_of_parity hηP hθP hρ hsP hΦP]
    simp
  · rw [map_pairOperator_of_chargeConj hηC hθC hanti hsC hΦC hc]
    simp

end DiracField

end EpsilonEridani.QFT.Quarkonium
