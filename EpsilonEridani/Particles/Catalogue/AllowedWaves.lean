/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Basic
public import EpsilonEridani.QFT.Scattering.Amplitude.AllowedWaves
import Mathlib.Data.Sigma.Basic

/-!
# Parity-allowed waves from a particle catalogue

This module applies the two-body parity filter to quantum records, species and catalogue keys.
The record-level test requires all three intrinsic parities. The species and catalogue tests also
require both daughters to be massive. A defined empty set records a parity obstruction. Swapping
the daughters transports the wave set to the reversed spin indices.
-/

public section

namespace EpsilonEridani.Particles.Catalogue

open QFT.Scattering.Amplitude

namespace QuantumRecord

/-- The waves allowed by parity for three quantum records, using the parent's spin as total
angular momentum. The daughters are treated as massive. The result is absent if any intrinsic
parity is missing. -/
@[expose] def parityAllowedWaves (parent d₁ d₂ : QuantumRecord) :
    Option (Finset (PartialWaveLabel d₁.twoJ d₂.twoJ)) := do
  let p ← parent.parity
  let p₁ ← d₁.parity
  let p₂ ← d₂.parity
  return PartialWaveLabel.parityAllowedWaves d₁.twoJ d₂.twoJ parent.twoJ p p₁ p₂

variable {parent d₁ d₂ : QuantumRecord}

/-- A successful record-level result is the parity filter for the three recorded parities. -/
theorem parityAllowedWaves_eq_some_iff {waves : Finset (PartialWaveLabel d₁.twoJ d₂.twoJ)} :
    parent.parityAllowedWaves d₁ d₂ = some waves ↔
      ∃ p ∈ parent.parity, ∃ p₁ ∈ d₁.parity, ∃ p₂ ∈ d₂.parity,
        PartialWaveLabel.parityAllowedWaves d₁.twoJ d₂.twoJ parent.twoJ p p₁ p₂ = waves := by
  simp [parityAllowedWaves, Option.bind_eq_some_iff, Option.mem_def]

/-- The record-level parity test is defined exactly when all three parities are present. -/
@[simp] theorem isSome_parityAllowedWaves_iff :
    (parent.parityAllowedWaves d₁ d₂).isSome ↔
      parent.parity.isSome ∧ d₁.parity.isSome ∧ d₂.parity.isSome := by
  simp [Option.isSome_iff_exists, parityAllowedWaves_eq_some_iff, Option.mem_def]

/-- Reversing the daughter records maps each wave to its swapped label and preserves undefined
results. -/
theorem parityAllowedWaves_swap :
    parent.parityAllowedWaves d₂ d₁ =
      (parent.parityAllowedWaves d₁ d₂).map (Finset.map PartialWaveLabel.swap.toEmbedding) := by
  simp only [parityAllowedWaves, bind, Option.bind_comm d₂.parity d₁.parity, Option.map_bind,
    Function.comp_apply, Option.pure_def, Option.map_some,
    ← PartialWaveLabel.parityAllowedWaves_swap]

end QuantumRecord

namespace Species

/-- The waves allowed by parity for a transition with the specified species. The test is defined
when both daughters are massive and all three species have a parity. -/
@[expose] def parityAllowedWaves (parent d₁ d₂ : Species) :
    Option (Finset (PartialWaveLabel d₁.record.twoJ d₂.record.twoJ)) :=
  if d₁.IsMassive ∧ d₂.IsMassive then parent.record.parityAllowedWaves d₁.record d₂.record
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
  · simp [parityAllowedWaves, hm, QuantumRecord.parityAllowedWaves_eq_some_iff]
  · simp [parityAllowedWaves, hm, ← and_assoc]

/-- The parity test is defined exactly for massive daughters and three known parities. -/
@[simp] theorem isSome_parityAllowedWaves_iff :
    (parent.parityAllowedWaves d₁ d₂).isSome ↔
      d₁.IsMassive ∧ d₂.IsMassive ∧
        parent.record.parity.isSome ∧ d₁.record.parity.isSome ∧ d₂.record.parity.isSome := by
  by_cases hm : d₁.IsMassive ∧ d₂.IsMassive <;> simp [parityAllowedWaves, hm, ← and_assoc]

/-- Reversing the daughters maps each allowed wave to its swapped label and preserves
undefined results. -/
theorem parityAllowedWaves_swap :
    parent.parityAllowedWaves d₂ d₁ =
      (parent.parityAllowedWaves d₁ d₂).map (Finset.map PartialWaveLabel.swap.toEmbedding) := by
  by_cases hm : d₁.IsMassive ∧ d₂.IsMassive
  · simpa only [parityAllowedWaves, ite_eq_left hm, ite_eq_left (and_comm.1 hm)] using
      (QuantumRecord.parityAllowedWaves_swap (parent := parent.record)
        (d₁ := d₁.record) (d₂ := d₂.record))
  · simp only [parityAllowedWaves, ite_eq_right hm, ite_eq_right (mt and_comm.2 hm),
      Option.map_none]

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
@[simp] theorem isSome_parityAllowedWaves_iff :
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

/-- Reversing the daughter keys swaps the resolved spin indices and maps each wave to its
swapped label. Undefined results are preserved. -/
theorem parityAllowedWaves_swap :
    table.parityAllowedWaves parent d₂ d₁ =
      (table.parityAllowedWaves parent d₁ d₂).map
        (Sigma.map Prod.swap fun _ => Finset.map PartialWaveLabel.swap.toEmbedding) := by
  simp only [parityAllowedWaves, bind, Option.bind_comm (table.species d₂) (table.species d₁),
    Option.map_bind, Function.comp_apply, Option.pure_def, Option.map_some]
  apply congrArg (table.species parent).bind
  funext p
  apply congrArg (table.species d₁).bind
  funext s₁
  apply congrArg (table.species d₂).bind
  funext s₂
  simp only [Species.parityAllowedWaves_swap (parent := p) (d₁ := s₁) (d₂ := s₂), Option.bind_map,
    Function.comp_apply, Sigma.map_mk, Prod.swap_prod_mk]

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
