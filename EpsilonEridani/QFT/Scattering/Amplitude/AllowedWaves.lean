/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel

/-!
# Parity and exchange selection of two-body partial waves

Parity conservation selects the labels with
`P_parent = P₁ P₂ (-1)^L`. For identical daughters of spin `s`, exchange contributes
`(-1)^(2s - S)` from the coupled spin state and `(-1)^L` from the orbital state.
The required sign is `(-1)^(2s)`, so the exchange condition is even `L + S` for both
integer and half-integer daughter spin.

`PartialWaveLabel.exchangeSign` generalizes the orbital and spin factors of
`EpsilonEridani.Particles.Nuclei.ChannelLabel.exchangeSign`, which also includes an isospin
factor for two nucleons.

Reversing the daughter order preserves the parity condition and transports the finite wave set
along the equivalence of partial-wave labels.

## References

* S. U. Chung, *Spin formalisms*, CERN Yellow Report 71-8 (1971), two-body states with
  parity and identical-particle constraints, <https://cds.cern.ch/record/186421>.
* M. Jacob and G. C. Wick, *On the general theory of collisions for particles with spin*,
  Ann. Phys. 7 (1959) 404.
-/

public section

namespace EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel

open Finset

/-- The labels of total angular momentum `J` that conserve parity for the specified intrinsic
parities. -/
@[expose]
def parityAllowedWaves (twoS₁ twoS₂ twoJ : ℕ) (parentParity parity₁ parity₂ : ℤˣ) :
    Finset (PartialWaveLabel twoS₁ twoS₂) :=
  {c ∈ labels twoS₁ twoS₂ twoJ | parity₁ * parity₂ * c.orbitalParity = parentParity}

variable {twoS₁ twoS₂ twoJ : ℕ} {parentParity parity₁ parity₂ : ℤˣ}
  {c c' : PartialWaveLabel twoS₁ twoS₂}

@[simp] theorem mem_parityAllowedWaves :
    c ∈ parityAllowedWaves twoS₁ twoS₂ twoJ parentParity parity₁ parity₂ ↔
      c.twoJ = twoJ ∧ parity₁ * parity₂ * c.orbitalParity = parentParity := by
  simp only [parityAllowedWaves, mem_filter, mem_labels]

/-- Reversing the daughter spins and their intrinsic parities transports the allowed wave set
along the daughter swap. -/
theorem parityAllowedWaves_swap :
    parityAllowedWaves twoS₂ twoS₁ twoJ parentParity parity₂ parity₁ =
      (parityAllowedWaves twoS₁ twoS₂ twoJ parentParity parity₁ parity₂).map swap.toEmbedding := by
  ext c
  simp only [mem_map_equiv, swap_symm, mem_parityAllowedWaves, swap_apply_twoJ, orbitalParity_def,
    swap_apply_L, mul_comm parity₁ parity₂]

/-- The search for parity-allowed waves has orbital bound `L ≤ J + s₁ + s₂`. -/
theorem two_mul_L_le_of_mem_parityAllowedWaves
    (hc : c ∈ parityAllowedWaves twoS₁ twoS₂ twoJ parentParity parity₁ parity₂) :
    2 * c.L ≤ twoJ + twoS₁ + twoS₂ :=
  (mem_parityAllowedWaves.1 hc).1 ▸ c.two_mul_L_le_twoJ_add

/-- All waves allowed by the same parity constraint have the same orbital parity. -/
theorem even_L_iff_of_mem_parityAllowedWaves
    (hc : c ∈ parityAllowedWaves twoS₁ twoS₂ twoJ parentParity parity₁ parity₂)
    (hc' : c' ∈ parityAllowedWaves twoS₁ twoS₂ twoJ parentParity parity₁ parity₂) :
    Even c.L ↔ Even c'.L :=
  orbitalParity_eq_iff.1 (mul_left_cancel
    ((mem_parityAllowedWaves.1 hc).2.trans (mem_parityAllowedWaves.1 hc').2.symm))

/-- For equal daughter spins, the exchange sign of the orbital and coupled spin state,
`(-1)^L (-1)^(2s - S)`. The channel spin `S` is integral in this case. -/
@[expose] def exchangeSign {twoS : ℕ} (c : PartialWaveLabel twoS twoS) : ℤˣ :=
  c.orbitalParity * (-1) ^ (twoS - c.twoS / 2)

theorem exchangeSign_def {twoS : ℕ} (c : PartialWaveLabel twoS twoS) :
    c.exchangeSign = c.orbitalParity * (-1) ^ (twoS - c.twoS / 2) := (rfl)

/-- The exchange sign agrees with the spin-statistics sign precisely when `L + S` is even. -/
@[simp] theorem exchangeSign_eq_neg_one_pow_iff {twoS : ℕ} (c : PartialWaveLabel twoS twoS) :
    c.exchangeSign = (-1) ^ twoS ↔ Even (c.L + c.twoS / 2) := by
  have hS : c.twoS ≤ twoS + twoS := c.spin_triangle.1
  rw [exchangeSign_def, orbitalParity_def, ← pow_add]
  have hparity : (Even (c.L + (twoS - c.twoS / 2)) ↔ Even twoS) ↔
      Even (c.L + c.twoS / 2) := by
    simp only [Nat.even_iff]
    omega
  refine ⟨fun h => hparity.1 ?_, fun h => neg_one_pow_congr (hparity.2 h)⟩
  exact (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).symm.trans
    (h ▸ neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide))

/-- For two identical spin-zero daughters, exchange requires even orbital angular momentum. -/
@[simp] theorem exchangeSign_eq_one_iff (c : PartialWaveLabel 0 0) :
    c.exchangeSign = 1 ↔ Even c.L := by
  simpa only [pow_zero, twoS_eq_zero, Nat.zero_div, Nat.add_zero] using
    c.exchangeSign_eq_neg_one_pow_iff

/-- The waves allowed by parity and exchange for two identical massive daughters. -/
@[expose] def identicalParityAllowedWaves (twoS twoJ : ℕ) (parentParity daughterParity : ℤˣ) :
    Finset (PartialWaveLabel twoS twoS) :=
  {c ∈ parityAllowedWaves twoS twoS twoJ parentParity daughterParity daughterParity |
    c.exchangeSign = (-1) ^ twoS}

@[simp] theorem mem_identicalParityAllowedWaves {twoS : ℕ} {c : PartialWaveLabel twoS twoS}
    {daughterParity : ℤˣ} :
    c ∈ identicalParityAllowedWaves twoS twoJ parentParity daughterParity ↔
      c ∈ parityAllowedWaves twoS twoS twoJ parentParity daughterParity daughterParity ∧
      Even (c.L + c.twoS / 2) := by
  simp only [identicalParityAllowedWaves, mem_filter, exchangeSign_eq_neg_one_pow_iff]

/-- A pseudoscalar cannot decay to two spin-zero daughters of equal intrinsic parity under parity
conservation. -/
theorem parityAllowedWaves_pseudoscalar_eq_empty (daughterParity : ℤˣ) :
    parityAllowedWaves 0 0 0 (-1) daughterParity daughterParity = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨hJ, hp⟩ := mem_parityAllowedWaves.1 hc
  have hJL := twoJ_eq_two_mul_L_of_twoS_eq_zero c.twoS_eq_zero
  have hL : c.L = 0 := by omega
  simp [orbitalParity_def, hL] at hp

-- In particular, a pseudoscalar cannot decay to two pseudoscalars under parity conservation.
example : parityAllowedWaves 0 0 0 (-1) (-1) (-1) = ∅ :=
  parityAllowedWaves_pseudoscalar_eq_empty (-1)

/-- Two identical spin-zero daughters require even total angular momentum. If `2J` is not a
multiple of four, there are no waves for any choice of intrinsic parities. -/
theorem identicalParityAllowedWaves_spinZero_eq_empty_of_not_dvd
    (parentParity daughterParity : ℤˣ) (h : ¬ 4 ∣ twoJ) :
    identicalParityAllowedWaves 0 twoJ parentParity daughterParity = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨hp, hL⟩ := mem_identicalParityAllowedWaves.1 hc
  have hJ := (mem_parityAllowedWaves.1 hp).1
  have hJL := twoJ_eq_two_mul_L_of_twoS_eq_zero c.twoS_eq_zero
  simp only [twoS_eq_zero, Nat.zero_div, Nat.add_zero, Nat.even_iff] at hL
  omega

/-- A vector cannot decay to two identical spin-zero daughters, for either intrinsic parity. -/
theorem identicalParityAllowedWaves_vector_eq_empty (parentParity daughterParity : ℤˣ) :
    identicalParityAllowedWaves 0 2 parentParity daughterParity = ∅ :=
  identicalParityAllowedWaves_spinZero_eq_empty_of_not_dvd parentParity daughterParity (by decide)

/-- A positive-parity spin-two parent and two negative-parity vector daughters admit five labels.
The pairs listed are doubled channel spin and orbital angular momentum. -/
example : (parityAllowedWaves 2 2 4 1 (-1) (-1)).image (fun c => (c.twoS, c.L)) =
    {(0, 2), (2, 2), (4, 0), (4, 2), (4, 4)} := by
  decide +kernel

end EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel
