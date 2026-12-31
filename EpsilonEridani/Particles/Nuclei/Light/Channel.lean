/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel
import EpsilonEridani.QuantumMechanics.AngularMomentum.SelectionRulesExtensions

/-!
# Two-nucleon partial-wave channels and the deuteron channels

The relative motion of two spin-`1/2` particles is decomposed into partial-wave channels. A channel
is labelled by the total spin `S` of the pair, the orbital angular momentum `L` of the relative
motion, and the total angular momentum `J` to which they couple, subject to the triangle condition
`|L - S| ≤ J ≤ L + S`. The label is `ChannelLabel`, the case of two spins `1/2` of the partial-wave
label `EpsilonEridani.QFT.Scattering.Amplitude.PartialWaveLabel` of two particles of arbitrary spin.
That label stores the spins doubled; here `S ∈ {0, 1}` and `J` are integers, and they are read off
as `ChannelLabel.S` and `ChannelLabel.J`. The spectroscopic name `²ˢ⁺¹L_J` (for example `³S₁` or
`³D₁`) appears only in docstrings, so that no channel is identified by a string. The isospin of two
nucleons is `0` or `1`; the definitions take an arbitrary isospin `T`, and the theorems that need
the restriction take `T ≤ 1` as a hypothesis.

The parity of a channel is its orbital parity `(-1)^L` (`PartialWaveLabel.orbitalParity`): the
intrinsic parities of two nucleons are equal and cancel.

Two nucleons are identical fermions once isospin is included, so a two-nucleon state is
antisymmetric under the exchange of the two nucleons. In a channel of isospin `T`, the exchange acts
on the three factors of the state separately: by `(-1)^L` on the orbital factor (the relative
position changes sign), and by `(-1)^(S + 1)` on the spin factor and by `(-1)^(T + 1)` on the
isospin factor (two spin-`1/2` objects coupled to `1` are symmetric and coupled to `0` are
antisymmetric). These three eigenvalues are the definition of `ChannelLabel.exchangeSign`; their
derivation from the coupled states is not part of this module. The generalised Pauli principle,
`ChannelLabel.PauliAllowed`, demands that the exchange sign be `-1`; it holds exactly when
`L + S + T` is odd (`ChannelLabel.pauliAllowed_iff_odd`).

The deuteron has total angular momentum `1`, positive parity and isospin `0`. Total angular
momentum `1` and positive parity alone, with no input from the nucleon-nucleon interaction, admit
exactly the two channels `³S₁` and `³D₁` (`ChannelLabel.eq_tripletS1_or_eq_tripletD1_iff`), both
Pauli-allowed in isospin `0` (`ChannelLabel.pauliAllowed_tripletS1_zero`,
`ChannelLabel.pauliAllowed_tripletD1_zero`), so a deuteron wave function consists of the two radial
amplitudes of these channels; the spin-singlet channel with `J = 1` is `¹P₁`, of negative parity.
A two-nucleon channel with `J = 1` and positive parity is allowed by the Pauli principle exactly
in isospin `0`
(`ChannelLabel.pauliAllowed_iff_isospin_eq_zero_of_J_eq_one_of_orbitalParity_eq_one`):
there is no isospin-one two-nucleon state, and so no proton-proton or neutron-neutron state, with
the deuteron's spin and parity.

More generally, two Pauli-allowed channels with the same total angular momentum, parity and isospin
coincide unless they are the spin-triplet pair `³(J-1)_J` and `³(J+1)_J`
(`ChannelLabel.eq_or_isCoupledPair_of_pauliAllowed`, with the pair `ChannelLabel.IsCoupledPair`);
without the Pauli principle the same holds for channels of equal total spin
(`ChannelLabel.eq_or_isCoupledPair`). Conversely, the two channels of such a pair have equal parity
and the same Pauli status (`ChannelLabel.IsCoupledPair.orbitalParity_eq`,
`ChannelLabel.IsCoupledPair.pauliAllowed_iff`).
An interaction that conserves total angular momentum, parity and isospin, but not orbital angular
momentum, therefore couples channels only in such pairs; the tensor force is the standard example,
and the deuteron's `³S₁`-`³D₁` mixing is its case `J = 1`.

The isospin-zero statement is a case of a general one: a channel with `L + S` odd, such as a spin
triplet of even orbital angular momentum or a spin singlet of odd orbital angular momentum, is
Pauli-allowed exactly in isospin `0` (`ChannelLabel.pauliAllowed_iff_isospin_eq_zero`). A
proton-proton or neutron-neutron pair has isospin projection `±1`, hence isospin `1`, so these
channels are available to a proton-neutron pair and forbidden to a like-species pair.

## Main definitions

* `ChannelLabel`: the partial-wave label of two spin-`1/2` particles.
* `ChannelLabel.S`, `ChannelLabel.J`: the total spin and the total angular momentum of a channel,
  as integers.
* `ChannelLabel.exchangeSign`: the eigenvalue of nucleon exchange in a channel of given isospin.
* `ChannelLabel.PauliAllowed`: the generalised Pauli principle, exchange sign `-1`.
* `ChannelLabel.mk'`: a channel from the three triangle inequalities.
* `ChannelLabel.tripletS1`, `ChannelLabel.tripletD1`: the deuteron channels `³S₁` and `³D₁`.
* `ChannelLabel.IsCoupledPair`: two channels forming the spin-triplet pair `³(J-1)_J`, `³(J+1)_J`.

## Main results

* `ChannelLabel.exchangeSign_eq_neg_one_pow`: the exchange sign is `(-1)^(L + S + T)`.
* `ChannelLabel.pauliAllowed_iff_odd`: a channel of isospin `T` is Pauli-allowed exactly when
  `L + S + T` is odd.
* `ChannelLabel.pauliAllowed_iff_isospin_eq_zero`: a channel with `L + S` odd is allowed exactly
  in isospin `0`; the hypothesis `T ≤ 1` restricts the isospin to the two-nucleon range.
* `ChannelLabel.S_eq_of_orbitalParity_eq_of_pauliAllowed`: two channels allowed in the same isospin
  and of equal parity have equal total spin.
* `ChannelLabel.S_eq_one_and_L_add_one_eq_J_or_L_eq_J_add_one_of_odd_L_add_J`: a channel whose
  `L` and `J` have opposite parity, that is of parity `-(-1)^J`, is a spin triplet with
  `L = J ∓ 1`.
* `ChannelLabel.eq_tripletS1_or_eq_tripletD1_iff`: the two-nucleon channels with `J = 1` and
  positive parity are exactly `³S₁` and `³D₁`.
* `ChannelLabel.pauliAllowed_iff_isospin_eq_zero_of_odd_J_of_orbitalParity_eq_one`: a two-nucleon
  channel of odd `J` and positive parity is allowed exactly in isospin `0`; its case `J = 1` is
  `ChannelLabel.pauliAllowed_iff_isospin_eq_zero_of_J_eq_one_of_orbitalParity_eq_one`.
* `ChannelLabel.eq_or_isCoupledPair_of_pauliAllowed`: allowed two-nucleon channels sharing `J`,
  parity and isospin are equal or form the pair `³(J-1)_J`, `³(J+1)_J`; conversely, such a pair has
  equal parity and the same Pauli status (`ChannelLabel.IsCoupledPair.orbitalParity_eq`,
  `ChannelLabel.IsCoupledPair.pauliAllowed_iff`).

## References

* J. M. Blatt and V. F. Weisskopf, *Theoretical Nuclear Physics*, Wiley 1952: the two-nucleon
  states, the exclusion principle and the tensor force.
* K. S. Krane, *Introductory Nuclear Physics*, Wiley 1988, Chapter 4 (the deuteron and the force
  between nucleons).
-/

public section

open EpsilonEridani.QFT.Scattering.Amplitude

namespace EpsilonEridani.Particles.Nuclei

/-- A two-nucleon partial-wave channel: the partial-wave label of two spin-`1/2` particles. It
consists of the total spin `S ≤ 1` of the pair (`ChannelLabel.S`), the orbital angular momentum `L`
of the relative motion, and the total angular momentum `J` (`ChannelLabel.J`) to which they couple.
Its spectroscopic name is `²ˢ⁺¹L_J`. -/
abbrev ChannelLabel := PartialWaveLabel 1 1

namespace ChannelLabel

variable (c : ChannelLabel) (T : ℕ)

/-- The total spin of the two nucleons. Two spins `1/2` couple to an integer, so it is a natural
number, half the doubled channel spin `twoS`. -/
def S : ℕ := c.twoS / 2

/-- The total angular momentum of the two nucleons. Two spins `1/2` and an orbital angular momentum
couple to an integer, so it is a natural number, half the doubled total angular momentum `twoJ`. -/
def J : ℕ := c.twoJ / 2

/-- The doubled channel spin of a two-nucleon channel is `2S`. -/
@[simp] theorem twoS_eq_two_mul_S : c.twoS = 2 * c.S := by
  have := c.spin_triangle.2.2.2
  rw [S]
  omega

/-- The doubled total angular momentum of a two-nucleon channel is `2J`. -/
@[simp] theorem twoJ_eq_two_mul_J : c.twoJ = 2 * c.J := by
  have := Nat.even_iff.1 c.even_add_twoJ
  rw [J]
  omega

/-- The total spin of two spin-`1/2` particles is `0` or `1`. -/
theorem S_le_one : c.S ≤ 1 := by
  have := c.spin_triangle.1
  have := c.twoS_eq_two_mul_S
  omega

/-- A two-nucleon channel is determined by its total spin, orbital angular momentum and total
angular momentum. -/
@[ext]
protected theorem ext {c c' : ChannelLabel} (hS : c.S = c'.S) (hL : c.L = c'.L)
    (hJ : c.J = c'.J) : c = c' :=
  PartialWaveLabel.ext (by simp [hS]) hL (by simp [hJ])

/-- The channel of total spin `S ≤ 1`, orbital angular momentum `L` and total angular momentum `J`,
built from the three triangle inequalities `J ≤ L + S`, `L ≤ J + S` and `S ≤ J + L` instead of the
triangle rule in doubled units. -/
def mk' (S L J : ℕ) (hS : S ≤ 1) (hJ : J ≤ L + S) (hL : L ≤ J + S) (hS' : S ≤ J + L) :
    ChannelLabel where
  twoS := 2 * S
  L := L
  twoJ := 2 * J
  spin_triangle := by
    unfold PhyslibAlpha.Sl2.TriangleRule
    omega
  total_triangle := PhyslibAlpha.Sl2.triangleRule_two_mul_iff.2 ⟨by omega, by omega, by omega⟩

section mk'

variable {S L J : ℕ} {hS : S ≤ 1} {hJ : J ≤ L + S} {hL : L ≤ J + S} {hS' : S ≤ J + L}

@[simp] theorem mk'_S : (mk' S L J hS hJ hL hS').S = S :=
  Nat.mul_div_cancel_left S two_pos
@[simp] theorem mk'_L : (mk' S L J hS hJ hL hS').L = L := (rfl)
@[simp] theorem mk'_J : (mk' S L J hS hJ hL hS').J = J :=
  Nat.mul_div_cancel_left J two_pos

end mk'

/-- The orbital angular momentum of a two-nucleon channel is `J` or, in a spin triplet, `J ∓ 1`. -/
theorem L_eq_J_or_S_eq_one : c.L = c.J ∨ c.S = 1 ∧ (c.L + 1 = c.J ∨ c.L = c.J + 1) := by
  have := c.S_le_one
  have := c.twoJ_le_two_mul_L_add_twoS
  have := c.two_mul_L_le_twoJ_add_twoS
  have := c.twoS_eq_two_mul_S
  have := c.twoJ_eq_two_mul_J
  omega

/-- A spin-singlet channel has `L = J`. -/
theorem L_eq_J_of_S_eq_zero {c : ChannelLabel} (h : c.S = 0) : c.L = c.J := by
  have := PartialWaveLabel.twoJ_eq_two_mul_L_of_twoS_eq_zero (c := c) (by simp [h])
  have := c.twoJ_eq_two_mul_J
  omega

/-- A two-nucleon channel whose orbital and total angular momenta `L` and `J` have opposite parity
is a spin triplet with `L = J ∓ 1`, of `³(J-1)_J` or `³(J+1)_J`: the other case of
`ChannelLabel.L_eq_J_or_S_eq_one` has `L = J`. These are the channels of parity `-(-1)^J`, such as
`³S₁` and `³D₁` of odd `J` and positive parity, or `³P₂` and `³F₂` of even `J` and negative
parity. -/
theorem S_eq_one_and_L_add_one_eq_J_or_L_eq_J_add_one_of_odd_L_add_J {c : ChannelLabel}
    (h : Odd (c.L + c.J)) : c.S = 1 ∧ (c.L + 1 = c.J ∨ c.L = c.J + 1) := by
  have := c.L_eq_J_or_S_eq_one
  rw [Nat.odd_iff] at h
  omega

/-! ### The generalised Pauli principle -/

/-- The eigenvalue of the exchange of the two nucleons on a state in the channel `c` with isospin
`T`: the product of the channel's parity on the orbital factor, `(-1)^(S + 1)` on the spin factor
of the two spin-`1/2` nucleons and `(-1)^(T + 1)` on the isospin factor. -/
def exchangeSign : ℤˣ := c.orbitalParity * (-1) ^ (c.S + 1) * (-1) ^ (T + 1)

theorem exchangeSign_def :
    c.exchangeSign T = c.orbitalParity * (-1) ^ (c.S + 1) * (-1) ^ (T + 1) := (rfl)

/-- The exchange sign depends on `L + S + T` only: it is `(-1)^(L + S + T)`. -/
@[simp] theorem exchangeSign_eq_neg_one_pow : c.exchangeSign T = (-1) ^ (c.L + c.S + T) := by
  rw [exchangeSign_def, PartialWaveLabel.orbitalParity_def, ← pow_add, ← pow_add,
    show c.L + (c.S + 1) + (T + 1) = c.L + c.S + T + 2 by omega, pow_add]
  simp

/-- The generalised Pauli principle for a two-nucleon channel `c` of isospin `T`: a state of two
nucleons is antisymmetric under their exchange, so the exchange sign is `-1`. -/
def PauliAllowed : Prop := c.exchangeSign T = -1

theorem pauliAllowed_def : c.PauliAllowed T ↔ c.exchangeSign T = -1 := (Iff.rfl)

/-- A two-nucleon channel of isospin `T` is allowed by the Pauli principle exactly when
`L + S + T` is odd. -/
@[simp] theorem pauliAllowed_iff_odd : c.PauliAllowed T ↔ Odd (c.L + c.S + T) := by
  rw [pauliAllowed_def, exchangeSign_eq_neg_one_pow]
  exact neg_one_pow_eq_neg_one_iff_odd (by decide)

/-- The Pauli principle is decided by the parity of `L + S + T`. -/
instance : Decidable (c.PauliAllowed T) := decidable_of_iff' _ (c.pauliAllowed_iff_odd T)

/-- A channel with `L + S` odd, such as a spin triplet of even orbital angular momentum (`³S₁`,
`³D₁`) or a spin singlet of odd orbital angular momentum (`¹P₁`), is allowed by the Pauli principle
exactly in isospin `0`. The isospin of two nucleons is `0` or `1`, and the hypothesis `T ≤ 1`
restricts to this range; without it the statement fails, since `T = 2` makes `L + S + T` odd.
Since a proton-proton or neutron-neutron pair has isospin `1`, these channels are available to a
proton-neutron pair only. -/
theorem pauliAllowed_iff_isospin_eq_zero {c : ChannelLabel} {T : ℕ} (h : Odd (c.L + c.S))
    (hT : T ≤ 1) : c.PauliAllowed T ↔ T = 0 := by
  rw [pauliAllowed_iff_odd, Nat.odd_iff]
  rw [Nat.odd_iff] at h
  constructor <;> intro <;> omega

/-- Two channels of equal parity that are both allowed by the Pauli principle in the same isospin
have the same total spin: `L + S + T` and `L' + S' + T` are odd and `L ≡ L' (mod 2)`, so
`S ≡ S' (mod 2)`, and both spins are `0` or `1`. -/
theorem S_eq_of_orbitalParity_eq_of_pauliAllowed {c c' : ChannelLabel} {T : ℕ}
    (hP : c.orbitalParity = c'.orbitalParity) (h : c.PauliAllowed T) (h' : c'.PauliAllowed T) :
    c.S = c'.S := by
  have hL := PartialWaveLabel.orbitalParity_eq_iff.1 hP
  have := c.S_le_one
  have := c'.S_le_one
  simp only [pauliAllowed_iff_odd, Nat.odd_iff, Nat.even_iff] at h h' hL
  omega

/-! ### The deuteron channels -/

/-- The channel `³S₁`: total spin one, orbital angular momentum zero, total angular momentum one.
It is the dominant channel of the deuteron. -/
def tripletS1 : ChannelLabel := mk' 1 0 1 le_rfl (by omega) (by omega) (by omega)

/-- The channel `³D₁`: total spin one, orbital angular momentum two, total angular momentum one.
It is the channel admixed into the deuteron by the tensor force. -/
def tripletD1 : ChannelLabel := mk' 1 2 1 le_rfl (by omega) (by omega) (by omega)

@[simp] theorem tripletS1_S : tripletS1.S = 1 := mk'_S
@[simp] theorem tripletS1_L : tripletS1.L = 0 := (rfl)
@[simp] theorem tripletS1_J : tripletS1.J = 1 := mk'_J
@[simp] theorem tripletD1_S : tripletD1.S = 1 := mk'_S
@[simp] theorem tripletD1_L : tripletD1.L = 2 := (rfl)
@[simp] theorem tripletD1_J : tripletD1.J = 1 := mk'_J

/-- The channel `³S₁` has positive parity, the parity of the deuteron. -/
@[simp] theorem tripletS1_orbitalParity : tripletS1.orbitalParity = 1 := by
  simp

/-- The channel `³D₁` has positive parity, the parity of the deuteron. -/
@[simp] theorem tripletD1_orbitalParity : tripletD1.orbitalParity = 1 := by
  simp

/-- The channel `³S₁` is allowed by the Pauli principle in isospin `0`, the isospin of the
deuteron. -/
@[simp high] theorem pauliAllowed_tripletS1_zero : tripletS1.PauliAllowed 0 := by
  simp

/-- The channel `³D₁` is allowed by the Pauli principle in isospin `0`, the isospin of the
deuteron. -/
@[simp high] theorem pauliAllowed_tripletD1_zero : tripletD1.PauliAllowed 0 := by
  simp [Nat.odd_iff]

/-- The two deuteron channels are distinct. -/
@[simp] theorem tripletS1_ne_tripletD1 : tripletS1 ≠ tripletD1 := by
  simp [ChannelLabel.ext_iff]

/-- The two deuteron channels are distinct, in the reverse order. -/
@[simp] theorem tripletD1_ne_tripletS1 : tripletD1 ≠ tripletS1 :=
  tripletS1_ne_tripletD1.symm

/-- The two-nucleon channels with total angular momentum `1` and positive parity are exactly `³S₁`
and `³D₁`; the spin singlet with `J = 1` is `¹P₁`, of negative parity. These are the deuteron's
spin and parity, so a deuteron wave function lives in these two channels; the derivation uses no
property of the nucleon-nucleon interaction. -/
theorem eq_tripletS1_or_eq_tripletD1_iff {c : ChannelLabel} :
    c = tripletS1 ∨ c = tripletD1 ↔ c.J = 1 ∧ c.orbitalParity = 1 := by
  refine ⟨by rintro (rfl | rfl) <;> simp, fun ⟨hJ, hP⟩ => ?_⟩
  have := S_eq_one_and_L_add_one_eq_J_or_L_eq_J_add_one_of_odd_L_add_J
    ((c.orbitalParity_eq_one_iff.1 hP).add_odd (hJ ▸ odd_one))
  simp only [ChannelLabel.ext_iff, tripletS1_S, tripletS1_L, tripletS1_J, tripletD1_S, tripletD1_L,
    tripletD1_J]
  omega

/-- A two-nucleon channel of odd total angular momentum and positive parity is a spin triplet of
even orbital angular momentum `J ∓ 1`, so it is allowed by the Pauli principle exactly in isospin
`0`; the spin singlet of odd `J` has `L = J` odd, hence negative parity. -/
theorem pauliAllowed_iff_isospin_eq_zero_of_odd_J_of_orbitalParity_eq_one
    {c : ChannelLabel} {T : ℕ} (hJ : Odd c.J) (hP : c.orbitalParity = 1) (hT : T ≤ 1) :
    c.PauliAllowed T ↔ T = 0 := by
  refine pauliAllowed_iff_isospin_eq_zero ?_ hT
  have := S_eq_one_and_L_add_one_eq_J_or_L_eq_J_add_one_of_odd_L_add_J
    ((c.orbitalParity_eq_one_iff.1 hP).add_odd hJ)
  rw [Nat.odd_iff] at hJ ⊢
  omega

/-- A two-nucleon channel with total angular momentum `1` and positive parity is allowed by the
Pauli principle exactly in isospin `0`, the isospin of the deuteron; in isospin `1` the spin
triplets `³S₁` and `³D₁` are forbidden, and the spin singlet with `J = 1` is `¹P₁`, of negative
parity. -/
theorem pauliAllowed_iff_isospin_eq_zero_of_J_eq_one_of_orbitalParity_eq_one
    {c : ChannelLabel} {T : ℕ} (hJ : c.J = 1) (hP : c.orbitalParity = 1) (hT : T ≤ 1) :
    c.PauliAllowed T ↔ T = 0 :=
  pauliAllowed_iff_isospin_eq_zero_of_odd_J_of_orbitalParity_eq_one (hJ ▸ odd_one) hP hT

/-! ### Channels with the same conserved quantum numbers -/

/-- The channels `c` and `c'` are the spin-triplet pair `³(J-1)_J`, `³(J+1)_J` of a common total
angular momentum `J`, in either order: both are spin triplets of total angular momentum `J`, and
their orbital angular momenta are `J - 1` and `J + 1`. These are the coupled channels of the
two-nucleon problem, the pairs of channels that the tensor force mixes. -/
def IsCoupledPair (c c' : ChannelLabel) : Prop :=
  c.S = 1 ∧ c'.S = 1 ∧ c.J = c'.J ∧
    (c.L + 1 = c.J ∧ c'.L = c.J + 1 ∨ c'.L + 1 = c.J ∧ c.L = c.J + 1)

theorem isCoupledPair_def {c c' : ChannelLabel} :
    c.IsCoupledPair c' ↔ c.S = 1 ∧ c'.S = 1 ∧ c.J = c'.J ∧
      (c.L + 1 = c.J ∧ c'.L = c.J + 1 ∨ c'.L + 1 = c.J ∧ c.L = c.J + 1) :=
  (Iff.rfl)

/-- Being a coupled pair is decided by comparing the spins, orbital and total angular momenta. -/
instance {c c' : ChannelLabel} : Decidable (c.IsCoupledPair c') :=
  decidable_of_iff' _ isCoupledPair_def

theorem IsCoupledPair.symm {c c' : ChannelLabel} (h : c.IsCoupledPair c') : c'.IsCoupledPair c := by
  rw [isCoupledPair_def] at h ⊢
  omega

theorem isCoupledPair_comm {c c' : ChannelLabel} : c.IsCoupledPair c' ↔ c'.IsCoupledPair c :=
  ⟨IsCoupledPair.symm, IsCoupledPair.symm⟩

/-- The two channels of a coupled pair are distinct. -/
theorem IsCoupledPair.ne {c c' : ChannelLabel} (h : c.IsCoupledPair c') : c ≠ c' := by
  rintro rfl
  rw [isCoupledPair_def] at h
  omega

/-- The two channels of a coupled pair have the same parity: their orbital angular momenta differ
by two. -/
theorem IsCoupledPair.orbitalParity_eq {c c' : ChannelLabel} (h : c.IsCoupledPair c') :
    c.orbitalParity = c'.orbitalParity := by
  rw [PartialWaveLabel.orbitalParity_eq_iff, Nat.even_iff, Nat.even_iff]
  rw [isCoupledPair_def] at h
  omega

/-- The two channels of a coupled pair are allowed by the Pauli principle in the same isospins. -/
theorem IsCoupledPair.pauliAllowed_iff {c c' : ChannelLabel} {T : ℕ} (h : c.IsCoupledPair c') :
    c.PauliAllowed T ↔ c'.PauliAllowed T := by
  rw [pauliAllowed_iff_odd, pauliAllowed_iff_odd, Nat.odd_iff, Nat.odd_iff]
  rw [isCoupledPair_def] at h
  omega

/-- The deuteron channels `³S₁` and `³D₁` form the coupled pair of total angular momentum `1`. -/
theorem isCoupledPair_tripletS1_tripletD1 : tripletS1.IsCoupledPair tripletD1 := by
  simp [isCoupledPair_def]

/-- Two channels with the same total spin, total angular momentum and parity are either equal or the
spin-triplet pair `³(J-1)_J`, `³(J+1)_J`. -/
theorem eq_or_isCoupledPair {c c' : ChannelLabel} (hSS' : c.S = c'.S) (hJ : c.J = c'.J)
    (hP : c.orbitalParity = c'.orbitalParity) : c = c' ∨ c.IsCoupledPair c' := by
  have hP' := PartialWaveLabel.orbitalParity_eq_iff.1 hP
  have := c.L_eq_J_or_S_eq_one
  have := c'.L_eq_J_or_S_eq_one
  simp only [Nat.even_iff] at hP'
  rw [ChannelLabel.ext_iff, isCoupledPair_def]
  -- `L, L' ∈ {J - 1, J, J + 1}` with `J - 1` and `J + 1` only in a triplet, and `L ≡ L' (mod 2)`
  omega

/-- Two Pauli-allowed two-nucleon channels with the same total angular momentum, parity and isospin
are either equal or the spin-triplet pair `³(J-1)_J`, `³(J+1)_J`: equal parity and equal Pauli
status force equal total spin (`ChannelLabel.S_eq_of_orbitalParity_eq_of_pauliAllowed`). An
interaction conserving these quantum numbers can therefore mix channels only in such pairs, as the
tensor force mixes `³S₁` and `³D₁` in the deuteron. -/
theorem eq_or_isCoupledPair_of_pauliAllowed {c c' : ChannelLabel} {T : ℕ} (hJ : c.J = c'.J)
    (hP : c.orbitalParity = c'.orbitalParity) (h : c.PauliAllowed T) (h' : c'.PauliAllowed T) :
    c = c' ∨ c.IsCoupledPair c' :=
  eq_or_isCoupledPair (S_eq_of_orbitalParity_eq_of_pauliAllowed hP h h') hJ hP

end ChannelLabel

end EpsilonEridani.Particles.Nuclei
