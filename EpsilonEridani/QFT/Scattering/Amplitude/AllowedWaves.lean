/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Basic
public import EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel

/-!
# Parity and exchange selection of two-body partial waves

Parity conservation selects the labels with
`P_parent = P₁ P₂ (-1)^L`. For identical daughters of spin `s`, exchange contributes
`(-1)^(2s - S)` from the coupled spin state and `(-1)^L` from the orbital state.
The required sign is `(-1)^(2s)`, so the exchange condition is even `L + S` for both
integer and half-integer daughter spin.

The wave set for catalogue species is defined only for massive daughters and when all three
parities are supplied. A defined empty set records a selection-rule obstruction.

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

/-- A pseudoscalar cannot decay to two pseudoscalars under parity conservation. -/
theorem parityAllowedWaves_pseudoscalar_eq_empty :
    parityAllowedWaves 0 0 0 (-1) (-1) (-1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨hJ, hp⟩ := mem_parityAllowedWaves.1 hc
  have hJL := twoJ_eq_two_mul_L_of_twoS_eq_zero c.twoS_eq_zero
  have hL : c.L = 0 := by omega
  simp [orbitalParity_def, hL] at hp

/-- A vector cannot decay to two identical spin-zero daughters, for either intrinsic parity. -/
theorem identicalParityAllowedWaves_vector_eq_empty (parentParity daughterParity : ℤˣ) :
    identicalParityAllowedWaves 0 2 parentParity daughterParity = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨hp, hL⟩ := mem_identicalParityAllowedWaves.1 hc
  have hJ := (mem_parityAllowedWaves.1 hp).1
  have hJL := twoJ_eq_two_mul_L_of_twoS_eq_zero c.twoS_eq_zero
  simp only [twoS_eq_zero, Nat.zero_div, Nat.add_zero, Nat.even_iff] at hL
  omega

/-- A positive-parity spin-two parent and two negative-parity vector daughters admit five labels.
The pairs listed are doubled channel spin and orbital angular momentum. -/
example : (parityAllowedWaves 2 2 4 1 (-1) (-1)).image (fun c => (c.twoS, c.L)) =
    {(0, 2), (2, 2), (4, 0), (4, 2), (4, 4)} := by
  decide +kernel

end EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel

namespace EpsilonEridani.Particles.Catalogue

open QFT.Scattering.Amplitude

namespace Species

/-- The waves allowed by parity for a transition with the specified species. The test is defined
when both daughters are massive and all three species have a parity. -/
@[expose] def parityAllowedWaves (parent d₁ d₂ : Species) :
    Option (Finset (PartialWaveLabel d₁.record.twoJ d₂.record.twoJ)) :=
  if d₁.IsMassive ∧ d₂.IsMassive then do
    let p ← parent.record.parity
    let p₁ ← d₁.record.parity
    let p₂ ← d₂.record.parity
    return PartialWaveLabel.parityAllowedWaves _ _ parent.record.twoJ p p₁ p₂
  else none

variable {parent d₁ d₂ : Species}

/-- A successful species-level result is the parity filter for the three supplied parities. -/
theorem parityAllowedWaves_eq_some_iff
    {waves : Finset (PartialWaveLabel d₁.record.twoJ d₂.record.twoJ)} :
    parent.parityAllowedWaves d₁ d₂ = some waves ↔
      d₁.IsMassive ∧ d₂.IsMassive ∧
        ∃ p ∈ parent.record.parity, ∃ p₁ ∈ d₁.record.parity, ∃ p₂ ∈ d₂.record.parity,
          PartialWaveLabel.parityAllowedWaves _ _ parent.record.twoJ p p₁ p₂ = waves := by
  by_cases hm : d₁.IsMassive ∧ d₂.IsMassive
  · simp [parityAllowedWaves, hm, Option.bind_eq_some_iff, Option.mem_def]
  · simp [parityAllowedWaves, hm, ← and_assoc]

/-- The parity test is defined exactly for massive daughters and three known parities. -/
theorem isSome_parityAllowedWaves_iff :
    (parent.parityAllowedWaves d₁ d₂).isSome ↔
      d₁.IsMassive ∧ d₂.IsMassive ∧
        parent.record.parity.isSome ∧ d₁.record.parity.isSome ∧ d₂.record.parity.isSome := by
  simp [Option.isSome_iff_exists, parityAllowedWaves_eq_some_iff, Option.mem_def]

end Species

namespace Table

/-- The parity-conserving wave set for an ordered pair of daughter keys, indexed by the two
resolved daughter spins. The result is absent if a key cannot be resolved, a daughter fails the
massive-particle condition, or an intrinsic parity is absent. -/
@[expose] def parityAllowedWaves (table : Table) (parent d₁ d₂ : ℤ) :
    Option (Σ spins : ℕ × ℕ, Finset (PartialWaveLabel spins.1 spins.2)) := do
  let p ← table.species parent
  let s₁ ← table.species d₁
  let s₂ ← table.species d₂
  let waves ← p.parityAllowedWaves s₁ s₂
  return ⟨(s₁.record.twoJ, s₂.record.twoJ), waves⟩

variable {table small : Table} {parent d₁ d₂ : ℤ}
  {result : Σ spins : ℕ × ℕ, Finset (PartialWaveLabel spins.1 spins.2)}

/-- A successful catalogue result carries the resolved daughter spins and their wave set. -/
theorem parityAllowedWaves_eq_some_iff :
    table.parityAllowedWaves parent d₁ d₂ = some result ↔
      ∃ p ∈ table.species parent, ∃ s₁ ∈ table.species d₁, ∃ s₂ ∈ table.species d₂,
        ∃ waves ∈ p.parityAllowedWaves s₁ s₂,
          (⟨(s₁.record.twoJ, s₂.record.twoJ), waves⟩ : Σ spins : ℕ × ℕ,
            Finset (PartialWaveLabel spins.1 spins.2)) = result := by
  simp [parityAllowedWaves, Option.bind_eq_some_iff, Option.mem_def]

/-- The catalogue test is defined precisely for resolved species that pass the species-level
domain check. -/
theorem isSome_parityAllowedWaves_iff :
    (table.parityAllowedWaves parent d₁ d₂).isSome ↔
      ∃ p ∈ table.species parent, ∃ s₁ ∈ table.species d₁, ∃ s₂ ∈ table.species d₂,
        s₁.IsMassive ∧ s₂.IsMassive ∧
          p.record.parity.isSome ∧ s₁.record.parity.isSome ∧ s₂.record.parity.isSome := by
  rw [Option.isSome_iff_exists]
  simp only [parityAllowedWaves_eq_some_iff]
  constructor
  · rintro ⟨_, p, hp, s₁, h₁, s₂, h₂, waves, hw, -⟩
    exact ⟨p, hp, s₁, h₁, s₂, h₂, Species.isSome_parityAllowedWaves_iff.1
      (Option.isSome_of_mem hw)⟩
  · rintro ⟨p, hp, s₁, h₁, s₂, h₂, h⟩
    obtain ⟨waves, hw⟩ := Option.isSome_iff_exists.1 (Species.isSome_parityAllowedWaves_iff.2 h)
    exact ⟨_, p, hp, s₁, h₁, s₂, h₂, waves, Option.mem_def.2 hw, rfl⟩

/-- A result obtained in a restricted catalogue is unchanged at the same keys in the larger
catalogue, provided the larger catalogue contains no pair of opposite keys. -/
theorem parityAllowedWaves_mono (hkeys : ∀ k ∈ table, -k ∉ table)
    (hsub : small.entries ⊆ table.entries)
    (h : small.parityAllowedWaves parent d₁ d₂ = some result) :
    table.parityAllowedWaves parent d₁ d₂ = some result := by
  obtain ⟨p, hp, s₁, h₁, s₂, h₂, waves, hw, hr⟩ := parityAllowedWaves_eq_some_iff.1 h
  exact parityAllowedWaves_eq_some_iff.2
    ⟨p, table.species_mono hkeys hsub hp, s₁, table.species_mono hkeys hsub h₁,
      s₂, table.species_mono hkeys hsub h₂, waves, hw, hr⟩

end Table

end EpsilonEridani.Particles.Catalogue
