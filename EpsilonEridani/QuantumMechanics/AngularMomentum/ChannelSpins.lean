/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SelectionRules
public import Mathlib.Data.Finset.Card

/-!
# The channel spins of two spins

Two spins `s₁` and `s₂` couple to the total spins `|s₁ - s₂|, |s₁ - s₂| + 1, …, s₁ + s₂`, the
channel spins of the pair. They are stored doubled, so that half-integral values are natural
numbers: `channelSpins twoS₁ twoS₂` is the finite set of the values that the angular-momentum
triangle rule `PhyslibAlpha.Sl2.TriangleRule` allows for the doubled spins `twoS₁ = 2 s₁` and
`twoS₂ = 2 s₂`.

## Main definitions

* `channelSpins twoS₁ twoS₂`: the doubled channel spins of two particles of doubled spins `twoS₁`
  and `twoS₂`.

## Main results

* `channelSpins_eq_image`: the doubled channel spins listed as `2 (s₁ + s₂ - j)` for
  `j = 0, …, 2 min(s₁, s₂)`.
* `card_channelSpins`: two spins `s₁` and `s₂` couple to `2 min(s₁, s₂) + 1` channel spins.
-/

public section

open Finset PhyslibAlpha.Sl2

namespace EpsilonEridani.QuantumMechanics

variable {twoS₁ twoS₂ : ℕ}

/-- The doubled channel spins to which two spins couple, `|s₁ - s₂| ≤ S ≤ s₁ + s₂` in integer
steps. The body is exposed so that the kernel can compute concrete partial-wave sets. -/
@[expose] def channelSpins (twoS₁ twoS₂ : ℕ) : Finset ℕ :=
  {twoS ∈ range (twoS₁ + twoS₂ + 1) | TriangleRule twoS₁ twoS₂ twoS}

@[simp] theorem mem_channelSpins {twoS : ℕ} :
    twoS ∈ channelSpins twoS₁ twoS₂ ↔ TriangleRule twoS₁ twoS₂ twoS := by
  simp only [channelSpins, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => Nat.lt_succ_of_le h.1

/-- The doubled channel spins are `2 (s₁ + s₂ - j)` for `j = 0, …, 2 min(s₁, s₂)`. -/
theorem channelSpins_eq_image (twoS₁ twoS₂ : ℕ) :
    channelSpins twoS₁ twoS₂ =
      (range (min twoS₁ twoS₂ + 1)).image fun j => twoS₁ + twoS₂ - 2 * j := by
  ext twoS
  simp only [mem_channelSpins, ← exists_eq_iff_triangleRule, mem_image, mem_range,
    Fin.exists_iff, exists_prop]

/-- Two spins `s₁` and `s₂` couple to `2 min(s₁, s₂) + 1` channel spins. -/
@[simp] theorem card_channelSpins (twoS₁ twoS₂ : ℕ) :
    #(channelSpins twoS₁ twoS₂) = min twoS₁ twoS₂ + 1 := by
  rw [channelSpins_eq_image, card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj h
  omega

end EpsilonEridani.QuantumMechanics
