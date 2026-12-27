/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Order.Interval.Finset.Nat
public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SelectionRules
public import EpsilonEridani.QuantumMechanics.AngularMomentum.Helicities

/-!
# Partial-wave labels of two particles of arbitrary spin

A state of two massive particles of spins `s₁` and `s₂` and definite total angular momentum is
labelled in the `LS` basis by the channel spin `S` to which the two spins couple, the orbital
angular momentum `L` of the relative motion, and the total angular momentum `J` to which `S` and
`L` couple. `PartialWaveLabel twoS₁ twoS₂` is the type of these labels. Spins and total angular
momenta are stored doubled, so that half-integral values are natural numbers, and both couplings
are the angular-momentum triangle rule `PhyslibAlpha.Sl2.TriangleRule`; the orbital angular
momentum is an integer and is stored as itself.

For given `s₁`, `s₂` and `J` there are finitely many labels, `PartialWaveLabel.labels`. Their number
is the sum of `2 min(S, J) + 1` over the channel spins `S` when `2 s₁ + 2 s₂ + 2 J` is even
(`PartialWaveLabel.card_labels`), and there are none when it is odd
(`PartialWaveLabel.labels_eq_empty_iff`).

The same states are labelled in the helicity basis by the two helicities `λ₁` and `λ₂`, with
`|λᵢ| ≤ sᵢ` in integer steps. The component of the total angular momentum along the direction of
relative motion is `λ₁ - λ₂`, so `|λ₁ - λ₂| ≤ J`. The two bases have the same number of elements:
`PartialWaveLabel.card_labels_eq_card_helicityPairs`. The evenness hypothesis cannot be dropped:
two spinless particles have no label with `J = 1/2`, while `(0, 0)` satisfies `|λ₁ - λ₂| ≤ 1/2`.

The labels describe particles with all `2 sᵢ + 1` spin projections; they do not apply to massless
particles.

## Main definitions

* `PartialWaveLabel twoS₁ twoS₂`: the channel spin, orbital angular momentum and total angular
  momentum of two particles of doubled spins `twoS₁` and `twoS₂`.
* `PartialWaveLabel.orbitalParity`: the orbital factor `(-1)^L` of the parity.
* `PartialWaveLabel.labels twoS₁ twoS₂ twoJ`: the finite set of labels of doubled total angular
  momentum `twoJ`.
* `channelSpins twoS₁ twoS₂`: the doubled channel spins.
* `helicityPairs twoS₁ twoS₂ twoJ`: the pairs of doubled helicities
  (`EpsilonEridani.QuantumMechanics.helicities`) with `|λ₁ - λ₂| ≤ J`.

## Main results

* `card_channelSpins`: two spins `s₁` and `s₂` couple to `2 min(s₁, s₂) + 1` channel spins.
* `PartialWaveLabel.twoJ_eq_two_mul_L_of_twoS_eq_zero`: a label of channel spin zero has `J = L`.
* `PartialWaveLabel.card_labels`: when `2 s₁ + 2 s₂ + 2 J` is even, the number of labels is the sum
  over the channel spins `S` of `2 min(S, J) + 1`.
* `PartialWaveLabel.card_labels_eq_card_helicityPairs`: when `2 s₁ + 2 s₂ + 2 J` is even, there are
  as many labels as helicity pairs.
* `PartialWaveLabel.labels_eq_empty_iff`: there is no label exactly when `2 s₁ + 2 s₂ + 2 J` is odd.

## References

* M. Jacob and G. C. Wick, *On the general theory of collisions for particles with spin*, Ann.
  Phys. 7 (1959) 404: the helicity basis and its relation to the `LS` basis.
* S. U. Chung, *Spin formalisms*, CERN Yellow Report 71-8 (1971).
-/

public section

open Finset PhyslibAlpha.Sl2 EpsilonEridani.QuantumMechanics

namespace EpsilonEridani.QFT.Scattering.Amplitude

/-- A partial-wave label of two particles of doubled spins `twoS₁` and `twoS₂`: the doubled channel
spin `2S`, the orbital angular momentum `L` and the doubled total angular momentum `2J`, such that
the two spins couple to `S`, and `S` and `L` couple to `J`. -/
@[ext]
structure PartialWaveLabel (twoS₁ twoS₂ : ℕ) where
  /-- The doubled channel spin. -/
  twoS : ℕ
  /-- The orbital angular momentum of the relative motion. -/
  L : ℕ
  /-- The doubled total angular momentum. -/
  twoJ : ℕ
  /-- The two spins couple to the channel spin. -/
  spin_triangle : TriangleRule twoS₁ twoS₂ twoS
  /-- The channel spin and the orbital angular momentum couple to the total angular momentum. -/
  total_triangle : TriangleRule twoS (2 * L) twoJ

deriving instance DecidableEq for PartialWaveLabel

variable {twoS₁ twoS₂ twoJ : ℕ}

/-! ### Channel spins and helicity pairs -/

/-- The doubled channel spins to which two spins couple, `|s₁ - s₂| ≤ S ≤ s₁ + s₂` in integer
steps. -/
def channelSpins (twoS₁ twoS₂ : ℕ) : Finset ℕ :=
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

/-- The pairs of doubled helicities `(2λ₁, 2λ₂)` of two massive particles for which `λ₁ - λ₂`, the
component of the total angular momentum along the relative motion, is at most `J` in absolute
value. -/
def helicityPairs (twoS₁ twoS₂ twoJ : ℕ) : Finset (ℤ × ℤ) :=
  {m ∈ helicities twoS₁ ×ˢ helicities twoS₂ | |m.1 - m.2| ≤ twoJ}

@[simp] theorem mem_helicityPairs {m : ℤ × ℤ} :
    m ∈ helicityPairs twoS₁ twoS₂ twoJ ↔
      (m.1 ∈ helicities twoS₁ ∧ m.2 ∈ helicities twoS₂) ∧ |m.1 - m.2| ≤ twoJ := by
  simp only [helicityPairs, mem_filter, mem_product]

namespace PartialWaveLabel

variable (c : PartialWaveLabel twoS₁ twoS₂)

/-! ### The triangle inequalities -/

theorem twoJ_le_two_mul_L_add_twoS : c.twoJ ≤ 2 * c.L + c.twoS := by
  have := c.total_triangle.1
  omega

theorem two_mul_L_le_twoJ_add_twoS : 2 * c.L ≤ c.twoJ + c.twoS := by
  have := c.total_triangle.2.2.1
  omega

theorem twoS_le_twoJ_add_two_mul_L : c.twoS ≤ c.twoJ + 2 * c.L := by
  have := c.total_triangle.2.1
  omega

/-- The orbital angular momentum is bounded by `L ≤ J + s₁ + s₂`. -/
theorem two_mul_L_le_twoJ_add : 2 * c.L ≤ c.twoJ + twoS₁ + twoS₂ := by
  have := c.two_mul_L_le_twoJ_add_twoS
  have := c.spin_triangle.1
  omega

/-- The channel spin and the total angular momentum are both integral or both half-integral. -/
theorem even_twoS_add_twoJ : Even (c.twoS + c.twoJ) := by
  have := c.total_triangle.2.2.2
  rw [Nat.even_iff]
  omega

/-- The spins of the two particles and the total angular momentum add up to an integer. -/
theorem even_add_twoJ : Even (twoS₁ + twoS₂ + c.twoJ) := by
  have := c.spin_triangle.2.2.2
  have := c.even_twoS_add_twoJ
  rw [Nat.even_iff] at *
  omega

/-- A label of channel spin zero, such as every label of two spinless particles and the spin
singlet of two particles of equal spin, has total angular momentum `J = L`. -/
theorem twoJ_eq_two_mul_L_of_twoS_eq_zero {c : PartialWaveLabel twoS₁ twoS₂} (h : c.twoS = 0) :
    c.twoJ = 2 * c.L := by
  have := c.twoJ_le_two_mul_L_add_twoS
  have := c.two_mul_L_le_twoJ_add_twoS
  omega

/-! ### Orbital parity -/

/-- The orbital factor `(-1)^L` of the parity of a two-particle state. The parity of the state is
this factor times the intrinsic parities of the two particles. -/
def orbitalParity : ℤˣ := (-1) ^ c.L

theorem orbitalParity_def : c.orbitalParity = (-1) ^ c.L := (rfl)

@[simp] theorem orbitalParity_eq_one_iff : c.orbitalParity = 1 ↔ Even c.L :=
  neg_one_pow_eq_one_iff_even (by decide)

@[simp] theorem orbitalParity_eq_neg_one_iff : c.orbitalParity = -1 ↔ Odd c.L :=
  neg_one_pow_eq_neg_one_iff_odd (by decide)

/-- Two labels, possibly of different pairs of particles, have the same orbital parity exactly when
their orbital angular momenta have the same parity. -/
theorem orbitalParity_eq_iff {twoS₁' twoS₂' : ℕ} {c : PartialWaveLabel twoS₁ twoS₂}
    {c' : PartialWaveLabel twoS₁' twoS₂'} :
    c.orbitalParity = c'.orbitalParity ↔ (Even c.L ↔ Even c'.L) :=
  ⟨fun h => c.orbitalParity_eq_one_iff.symm.trans (by rw [h, orbitalParity_eq_one_iff]),
    fun h => by simpa only [orbitalParity_def] using neg_one_pow_congr (R := ℤˣ) h⟩

/-! ### The labels of given total angular momentum -/

/-- The finite set of all labels of doubled total angular momentum `twoJ`; see
`PartialWaveLabel.mem_labels`. -/
def labels (twoS₁ twoS₂ twoJ : ℕ) : Finset (PartialWaveLabel twoS₁ twoS₂) :=
  (channelSpins twoS₁ twoS₂ ×ˢ range (twoJ + twoS₁ + twoS₂ + 1)).filterMap
    (fun p => if h : TriangleRule twoS₁ twoS₂ p.1 ∧ TriangleRule p.1 (2 * p.2) twoJ then
      some ⟨p.1, p.2, twoJ, h.1, h.2⟩ else none)
    (by
      intro p q c hp hq
      simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at hp hq
      obtain ⟨_, rfl⟩ := hp
      obtain ⟨_, h⟩ := hq
      simp only [PartialWaveLabel.mk.injEq] at h
      exact Prod.ext h.1.symm h.2.1.symm)

@[simp] theorem mem_labels {c : PartialWaveLabel twoS₁ twoS₂} :
    c ∈ labels twoS₁ twoS₂ twoJ ↔ c.twoJ = twoJ := by
  simp only [labels, mem_filterMap, mem_product, mem_channelSpins, mem_range,
    Option.dite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨p, -, -, rfl⟩
    rfl
  · rintro rfl
    have := c.two_mul_L_le_twoJ_add
    exact ⟨(c.twoS, c.L), ⟨c.spin_triangle, by omega⟩, ⟨c.spin_triangle, c.total_triangle⟩, rfl⟩

/-- There is no label of total angular momentum `J` exactly when `2 s₁ + 2 s₂ + 2 J` is odd. -/
theorem labels_eq_empty_iff : labels twoS₁ twoS₂ twoJ = ∅ ↔ Odd (twoS₁ + twoS₂ + twoJ) := by
  rw [← Nat.not_even_iff_odd]
  refine ⟨fun h he => ?_, fun h => eq_empty_of_forall_notMem fun c hc => h ?_⟩
  · -- the stretched channel spin `S = s₁ + s₂` couples to `J` with `L = |S - J|`
    rw [Nat.even_iff] at he
    have hc : (⟨twoS₁ + twoS₂, (max (twoS₁ + twoS₂) twoJ - min (twoS₁ + twoS₂) twoJ) / 2, twoJ,
        by unfold TriangleRule; omega, by unfold TriangleRule; omega⟩ :
        PartialWaveLabel twoS₁ twoS₂) ∈ labels twoS₁ twoS₂ twoJ := mem_labels.2 rfl
    simp [h] at hc
  · exact mem_labels.1 hc ▸ c.even_add_twoJ

/-- When `2S + 2J` is even, the number of labels of total angular momentum `J` with channel spin `S`
is `2 min(S, J) + 1`: the orbital angular momentum runs from `|S - J|` to `S + J`. -/
theorem card_filter_labels_twoS_eq {twoS : ℕ} (hS : TriangleRule twoS₁ twoS₂ twoS)
    (h : Even (twoS + twoJ)) :
    #{c ∈ labels twoS₁ twoS₂ twoJ | c.twoS = twoS} = min twoS twoJ + 1 := by
  rw [Nat.even_iff] at h
  have hL : #(Icc ((max twoS twoJ - min twoS twoJ) / 2) ((twoS + twoJ) / 2)) =
      min twoS twoJ + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [← hL]
  refine card_bij (fun c _ => c.L) (fun c hc => ?_) (fun c hc c' hc' hcc' => ?_) fun L hL => ?_
  · obtain ⟨hJ, rfl⟩ := mem_filter.1 hc
    rw [mem_labels] at hJ
    have := c.total_triangle
    unfold TriangleRule at this
    rw [mem_Icc]
    omega
  · simp only [mem_filter, mem_labels] at hc hc'
    exact PartialWaveLabel.ext (hc.2.trans hc'.2.symm) hcc' (hc.1.trans hc'.1.symm)
  · rw [mem_Icc] at hL
    exact ⟨⟨twoS, L, twoJ, hS, by unfold TriangleRule; omega⟩, by simp, rfl⟩

/-- The number of labels of total angular momentum `J` is the sum over the channel spins `S` of
`2 min(S, J) + 1`, when `2 s₁ + 2 s₂ + 2 J` is even; when it is odd there are none
(`PartialWaveLabel.labels_eq_empty_iff`). -/
theorem card_labels (h : Even (twoS₁ + twoS₂ + twoJ)) :
    #(labels twoS₁ twoS₂ twoJ) = ∑ twoS ∈ channelSpins twoS₁ twoS₂, (min twoS twoJ + 1) := by
  rw [card_eq_sum_card_fiberwise (f := twoS) (t := channelSpins twoS₁ twoS₂)
    fun c _ => mem_channelSpins.2 c.spin_triangle]
  refine sum_congr rfl fun twoS hS => ?_
  rw [mem_channelSpins] at hS
  refine card_filter_labels_twoS_eq hS ?_
  have := hS.2.2.2
  rw [Nat.even_iff] at *
  omega

/-- When `2 s₁ + 2 s₂ + 2 J` is even, the partial-wave labels of total angular momentum `J` are as
many as the pairs of helicities with `|λ₁ - λ₂| ≤ J`: the `LS` basis and the helicity basis have
the same number of elements. The hypothesis is needed, since for odd `2 s₁ + 2 s₂ + 2 J` there is no
label. -/
theorem card_labels_eq_card_helicityPairs (h : Even (twoS₁ + twoS₂ + twoJ)) :
    #(labels twoS₁ twoS₂ twoJ) = #(helicityPairs twoS₁ twoS₂ twoJ) := by
  -- In doubled units, the label `(S, L)` corresponds to the pair with `λ₁ - λ₂ = M`, where
  -- `M = 2L - max S J`, and `max (s₂ + λ₁) (s₁ + λ₂) = S`.
  rw [Nat.even_iff] at h
  refine card_bij
    (fun c _ => (c.twoS - max (twoS₂ : ℤ) (twoS₁ - (2 * c.L - max c.twoS twoJ)),
      c.twoS - max (twoS₂ : ℤ) (twoS₁ - (2 * c.L - max c.twoS twoJ)) -
        (2 * c.L - max c.twoS twoJ))) (fun c hc => ?_) (fun c hc c' hc' hcc' => ?_) ?_
  · have h₁ := c.spin_triangle
    have h₂ := c.total_triangle
    rw [mem_labels] at hc
    unfold TriangleRule at h₁ h₂
    simp only [mem_helicityPairs, mem_helicities, abs_le, Int.even_iff]
    omega
  · have h₁ := c.spin_triangle
    have h₂ := c.total_triangle
    have h₁' := c'.spin_triangle
    have h₂' := c'.total_triangle
    rw [mem_labels] at hc hc'
    unfold TriangleRule at h₁ h₂ h₁' h₂'
    rw [Prod.mk.injEq] at hcc'
    rw [PartialWaveLabel.ext_iff]
    omega
  · rintro ⟨m₁, m₂⟩ hm
    simp only [mem_helicityPairs, mem_helicities, abs_le, Int.even_iff] at hm
    obtain ⟨S, hS⟩ : ∃ S : ℕ, (S : ℤ) = max (twoS₂ + m₁) (twoS₁ + m₂) :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨L, hL⟩ : ∃ L : ℕ, 2 * (L : ℤ) - max (S : ℤ) twoJ = m₁ - m₂ :=
      ⟨((max (S : ℤ) twoJ + m₁ - m₂) / 2).toNat, by omega⟩
    refine ⟨⟨S, L, twoJ, by unfold TriangleRule; omega, by unfold TriangleRule; omega⟩,
      mem_labels.2 rfl, ?_⟩
    simp only [Prod.mk.injEq]
    omega

/-- The evenness hypothesis of `PartialWaveLabel.card_labels_eq_card_helicityPairs` is needed: two
spinless particles have no label with `J = 1/2`, but one pair of helicities. -/
example : labels 0 0 1 = ∅ ∧ helicityPairs 0 0 1 = {(0, 0)} :=
  ⟨labels_eq_empty_iff.2 (by decide), by simp only [helicityPairs, helicities_eq_image]; decide⟩

/-- Two spin-`1/2` particles have four labels with `J = 1`: `¹P₁`, `³S₁`, `³P₁` and `³D₁`. -/
example : #(labels 1 1 2) = 4 := by
  rw [card_labels (by decide)]
  decide

end PartialWaveLabel

end EpsilonEridani.QFT.Scattering.Amplitude
