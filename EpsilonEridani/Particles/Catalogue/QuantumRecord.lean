/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Finset.Card

/-!
# Quantum numbers of particle species

A catalogue distinguishes spin and isospin in doubled units from additive quantum numbers.
Charge and baryon number are integers in thirds of their usual units, accommodating quarks
as well as hadrons. An absent parity, C-parity, G-parity or isospin is recorded as
`none`. The well-formedness predicate checks the compatibility of the recorded assignments,
including the spin and fermion-number parity condition. It is decidable on concrete records.

The additive numbers form a separate record containing the particle quantum numbers entering
the Gell-Mann–Nishijima relation. For hadrons, the relation determines the electric charge
from the third component of isospin, baryon number and the flavour quantum numbers. The finite set
`isospinCharges` enumerates the corresponding charges in thirds for a fixed isospin and
baryon-number and flavour sum `B + S + C + B′ + T`. When a charge assignment is possible,
the set has `2I + 1` members, spaced by one unit of electric charge. Two records have the same
multiplet quantum numbers, `QuantumRecord.SameMultipletQuantumNumbers`, when they agree in the
quantum numbers labelling an isospin multiplet: spin, parity, isospin and baryon, lepton and
flavour numbers. They may differ in electric charge, C-parity and G-parity. Members of one
isospin multiplet are related in this way, but the relation does not single out a multiplet:
excitations with the same quantum numbers are related too.

## References

* Particle Data Group, *Review of Particle Physics* (2026), review "Quark model".
-/

public section

namespace EpsilonEridani.Particles.Catalogue

/-- The additive quantum numbers of a particle species. Charge and baryon number are in thirds,
and the other numbers are in integer units. -/
@[ext]
structure AdditiveQuantumNumbers where
  /-- Three times electric charge in units of the positron charge. -/
  charge3 : ℤ
  /-- Three times baryon number. -/
  baryon3 : ℤ
  /-- Lepton number. -/
  lepton : ℤ
  /-- Strangeness, counting strange antiquarks minus strange quarks. -/
  strangeness : ℤ
  /-- Charm, counting charm quarks minus charm antiquarks. -/
  charm : ℤ
  /-- Bottomness, counting bottom antiquarks minus bottom quarks. -/
  bottomness : ℤ
  /-- Topness, counting top quarks minus top antiquarks. -/
  topness : ℤ

namespace AdditiveQuantumNumbers

/-- All additive quantum numbers vanish. -/
def IsAllZero (a : AdditiveQuantumNumbers) : Prop :=
  a.charge3 = 0 ∧ a.baryon3 = 0 ∧ a.lepton = 0 ∧ a.strangeness = 0 ∧ a.charm = 0 ∧
    a.bottomness = 0 ∧ a.topness = 0

theorem isAllZero_iff (a : AdditiveQuantumNumbers) : a.IsAllZero ↔
    a.charge3 = 0 ∧ a.baryon3 = 0 ∧ a.lepton = 0 ∧ a.strangeness = 0 ∧ a.charm = 0 ∧
      a.bottomness = 0 ∧ a.topness = 0 := Iff.rfl

instance : DecidablePred IsAllZero := fun a =>
  decidable_of_iff _ (a.isAllZero_iff).symm

/-- Three times the baryon-number and flavour sum `B + S + C + B′ + T` in the generalized
Gell-Mann–Nishijima relation (PDG, Eq. 15.1). The unscaled sum can differ from the PDG
hypercharge `Y = B + S − (C − B′ + T)/3` (Eq. 15.2) when heavy-flavour numbers are nonzero. -/
@[expose]
def baryonFlavorSum3 (a : AdditiveQuantumNumbers) : ℤ :=
  a.baryon3 + 3 * (a.strangeness + a.charm + a.bottomness + a.topness)

theorem baryonFlavorSum3_def (a : AdditiveQuantumNumbers) :
    a.baryonFlavorSum3 =
      a.baryon3 + 3 * (a.strangeness + a.charm + a.bottomness + a.topness) := (rfl)

/-- The Gell-Mann–Nishijima relation `Q = I₃ + (B + S + C + B′ + T)/2`, with the isospin
projection `twoI3` given in doubled units. -/
def GellMannNishijima (a : AdditiveQuantumNumbers) (twoI3 : ℤ) : Prop :=
  2 * a.charge3 = 3 * twoI3 + a.baryonFlavorSum3

theorem gellMannNishijima_iff (a : AdditiveQuantumNumbers) (twoI3 : ℤ) :
    a.GellMannNishijima twoI3 ↔ 2 * a.charge3 = 3 * twoI3 + a.baryonFlavorSum3 := Iff.rfl

instance (a : AdditiveQuantumNumbers) : DecidablePred a.GellMannNishijima := fun m =>
  decidable_of_iff _ (a.gellMannNishijima_iff m).symm

end AdditiveQuantumNumbers

/-- The recorded quantum numbers of a particle species. Spin is `2J` and isospin, when present,
is `2I`. The optional signs have values in `ℤˣ`, hence are always `+1` or `-1`. -/
@[ext]
structure QuantumRecord extends AdditiveQuantumNumbers where
  /-- Twice the spin. -/
  twoJ : ℕ
  /-- Parity, where defined. -/
  parity : Option ℤˣ
  /-- C-parity (charge-conjugation eigenvalue), where defined. -/
  cParity : Option ℤˣ
  /-- G-parity, where defined. -/
  gParity : Option ℤˣ
  /-- Twice the isospin, where defined. -/
  twoI : Option ℕ

-- Expose the decision procedures so that importing modules can decide concrete record equalities.
@[expose] section

deriving instance DecidableEq for AdditiveQuantumNumbers, QuantumRecord

end

namespace QuantumRecord

/-- Compatibility of the recorded quantum numbers: C-parity requires vanishing
additive numbers, G-parity requires isospin and vanishing baryon, lepton and flavour numbers,
and when all three of `C`, `G` and `I` are present, `I` is integral and `G = C · (-1)^I`.
The doubled spin is odd exactly when `3B + L` is odd (`L` is lepton number). -/
def IsWellFormed (q : QuantumRecord) : Prop :=
  (q.cParity.isSome → q.toAdditiveQuantumNumbers.IsAllZero) ∧
    (q.gParity.isSome → q.twoI.isSome ∧ q.baryon3 = 0 ∧ q.lepton = 0 ∧
      q.strangeness = 0 ∧ q.charm = 0 ∧ q.bottomness = 0 ∧ q.topness = 0) ∧
    (∀ c ∈ q.cParity, ∀ g ∈ q.gParity, ∀ i ∈ q.twoI,
      Even i ∧ g = c * (-1) ^ (i / 2)) ∧
    (Odd q.twoJ ↔ Odd (q.baryon3 + q.lepton))

theorem isWellFormed_iff (q : QuantumRecord) : q.IsWellFormed ↔
    (q.cParity.isSome → q.toAdditiveQuantumNumbers.IsAllZero) ∧
      (q.gParity.isSome → q.twoI.isSome ∧ q.baryon3 = 0 ∧ q.lepton = 0 ∧
        q.strangeness = 0 ∧ q.charm = 0 ∧ q.bottomness = 0 ∧ q.topness = 0) ∧
      (∀ c ∈ q.cParity, ∀ g ∈ q.gParity, ∀ i ∈ q.twoI,
        Even i ∧ g = c * (-1) ^ (i / 2)) ∧
      (Odd q.twoJ ↔ Odd (q.baryon3 + q.lepton)) := Iff.rfl

instance : DecidablePred IsWellFormed := fun q =>
  decidable_of_iff _ (q.isWellFormed_iff).symm

/-- In a well-formed record, the presence of a charge-conjugation eigenvalue requires all
additive quantum numbers to vanish. -/
theorem IsWellFormed.isAllZero_of_cParity_isSome {q : QuantumRecord}
    (h : q.IsWellFormed) (hc : q.cParity.isSome) : q.toAdditiveQuantumNumbers.IsAllZero :=
  (q.isWellFormed_iff.mp h).1 hc

/-- A charged particle cannot carry a charge-conjugation eigenvalue. -/
theorem not_isWellFormed_of_charge3_ne_zero_of_cParity_isSome {q : QuantumRecord}
    (hq : q.charge3 ≠ 0) (hc : q.cParity.isSome) : ¬ q.IsWellFormed := fun h =>
  hq ((q.toAdditiveQuantumNumbers.isAllZero_iff.mp (h.isAllZero_of_cParity_isSome hc)).1)

/-- In a well-formed record, the presence of G-parity requires isospin. -/
theorem IsWellFormed.twoI_isSome_of_gParity_isSome {q : QuantumRecord} (h : q.IsWellFormed)
    (hg : q.gParity.isSome) : q.twoI.isSome :=
  ((q.isWellFormed_iff.mp h).2.1 hg).1

/-- In a well-formed record, the presence of G-parity requires vanishing baryon, lepton and
flavour numbers. -/
theorem IsWellFormed.baryon3_lepton_flavors_eq_zero_of_gParity_isSome {q : QuantumRecord}
    (h : q.IsWellFormed) (hg : q.gParity.isSome) : q.baryon3 = 0 ∧ q.lepton = 0 ∧
      q.strangeness = 0 ∧ q.charm = 0 ∧ q.bottomness = 0 ∧ q.topness = 0 :=
  ((q.isWellFormed_iff.mp h).2.1 hg).2

/-- The spin and fermion-number parity condition on a well-formed record. -/
theorem IsWellFormed.odd_twoJ_iff {q : QuantumRecord} (h : q.IsWellFormed) :
    Odd q.twoJ ↔ Odd (q.baryon3 + q.lepton) := (q.isWellFormed_iff.mp h).2.2.2

/-- When C-parity, G-parity and isospin are all present, isospin is integral and
`G = C · (-1)^I`. -/
theorem IsWellFormed.even_twoI_and_gParity_eq {q : QuantumRecord} (h : q.IsWellFormed)
    {c g : ℤˣ} {i : ℕ} (hc : c ∈ q.cParity) (hg : g ∈ q.gParity) (hi : i ∈ q.twoI) :
    Even i ∧ g = c * (-1) ^ (i / 2) := (q.isWellFormed_iff.mp h).2.2.1 c hc g hg i hi

/-- Two records have the same multiplet quantum numbers, those labelling an isospin multiplet:
equal spin, parity and isospin and equal baryon, lepton and flavour numbers. Their electric
charges, C-parities and G-parities may differ. The members of one isospin multiplet are related
in this way, but so are records of distinct multiplets with the same quantum numbers. -/
def SameMultipletQuantumNumbers (q r : QuantumRecord) : Prop :=
  q.twoJ = r.twoJ ∧ q.parity = r.parity ∧ q.twoI = r.twoI ∧ q.baryon3 = r.baryon3 ∧
    q.lepton = r.lepton ∧ q.strangeness = r.strangeness ∧ q.charm = r.charm ∧
    q.bottomness = r.bottomness ∧ q.topness = r.topness

theorem sameMultipletQuantumNumbers_iff (q r : QuantumRecord) : q.SameMultipletQuantumNumbers r ↔
    q.twoJ = r.twoJ ∧ q.parity = r.parity ∧ q.twoI = r.twoI ∧ q.baryon3 = r.baryon3 ∧
      q.lepton = r.lepton ∧ q.strangeness = r.strangeness ∧ q.charm = r.charm ∧
      q.bottomness = r.bottomness ∧ q.topness = r.topness := Iff.rfl

instance : DecidableRel SameMultipletQuantumNumbers := fun q r =>
  decidable_of_iff _ (sameMultipletQuantumNumbers_iff q r).symm

namespace SameMultipletQuantumNumbers

/-- Every record has the same multiplet quantum numbers as itself. -/
@[refl]
theorem refl (q : QuantumRecord) : q.SameMultipletQuantumNumbers q := by
  simp [sameMultipletQuantumNumbers_iff]

@[symm]
theorem symm {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    r.SameMultipletQuantumNumbers q := by
  simp_all [sameMultipletQuantumNumbers_iff]

@[trans]
theorem trans {q r t : QuantumRecord} (h : q.SameMultipletQuantumNumbers r)
    (h' : r.SameMultipletQuantumNumbers t) : q.SameMultipletQuantumNumbers t := by
  simp_all [sameMultipletQuantumNumbers_iff]

theorem twoJ_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) : q.twoJ = r.twoJ :=
  h.1

theorem parity_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.parity = r.parity :=
  h.2.1

theorem twoI_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) : q.twoI = r.twoI :=
  h.2.2.1

theorem baryon3_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.baryon3 = r.baryon3 :=
  h.2.2.2.1

theorem lepton_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.lepton = r.lepton :=
  h.2.2.2.2.1

theorem strangeness_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.strangeness = r.strangeness :=
  h.2.2.2.2.2.1

theorem charm_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.charm = r.charm :=
  h.2.2.2.2.2.2.1

theorem bottomness_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.bottomness = r.bottomness :=
  h.2.2.2.2.2.2.2.1

theorem topness_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.topness = r.topness :=
  h.2.2.2.2.2.2.2.2

/-- Records with the same multiplet quantum numbers have the same baryon-number and flavour sum.
-/
theorem baryonFlavorSum3_eq {q r : QuantumRecord} (h : q.SameMultipletQuantumNumbers r) :
    q.baryonFlavorSum3 = r.baryonFlavorSum3 := by
  simp only [AdditiveQuantumNumbers.baryonFlavorSum3_def, h.baryon3_eq, h.strangeness_eq,
    h.charm_eq, h.bottomness_eq, h.topness_eq]

end SameMultipletQuantumNumbers

/-- Having the same multiplet quantum numbers is an equivalence relation on records. -/
theorem sameMultipletQuantumNumbers_equivalence : Equivalence SameMultipletQuantumNumbers :=
  ⟨SameMultipletQuantumNumbers.refl, SameMultipletQuantumNumbers.symm,
    SameMultipletQuantumNumbers.trans⟩

end QuantumRecord

/-! ### Electric charges of an isospin multiplet -/

/-- The set of electric charges (in thirds) admitted by the Gell-Mann–Nishijima relation at fixed
`twoI = 2I` and `baryonFlavorSum3 = 3(B + S + C + B′ + T)`. The lowest projection is `-I`,
so the lowest charge in thirds is `(baryonFlavorSum3 - 3 * twoI) / 2`, and successive
projections increase it by three. If the numerator is odd, no integer charge in thirds is
possible. -/
@[expose]
def isospinCharges (twoI : ℕ) (baryonFlavorSum3 : ℤ) : Finset ℤ :=
  if Even (baryonFlavorSum3 - 3 * (twoI : ℤ)) then
    (Finset.range (twoI + 1)).image
      (fun j : ℕ => (baryonFlavorSum3 - 3 * (twoI : ℤ)) / 2 + 3 * (j : ℤ))
  else ∅

/-- Membership in the charge set is equivalent to an allowed doubled isospin projection and
the Gell-Mann–Nishijima relation. The projection ranges from `-2I` to `2I` in steps of two. -/
theorem mem_isospinCharges_iff {i : ℕ} {y c : ℤ} :
    c ∈ isospinCharges i y ↔
      ∃ m : ℤ, -(i : ℤ) ≤ m ∧ m ≤ i ∧ Even (m + i) ∧ 2 * c = 3 * m + y := by
  unfold isospinCharges
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_range, Int.even_iff]
    rw [Int.even_iff] at h
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨2 * (j : ℤ) - i, by omega, by omega, by omega, by omega⟩
    · rintro ⟨m, hm₁, hm₂, hm₃, hc⟩
      refine ⟨((m + i) / 2).toNat, by omega, ?_⟩
      omega
  · simp only [Finset.notMem_empty, false_iff, not_exists, not_and, Int.even_iff] at ⊢ h
    omega

/-- The permitted charges are exactly those with projections satisfying the hadronic
Gell-Mann–Nishijima relation. -/
theorem AdditiveQuantumNumbers.charge3_mem_isospinCharges_iff (a : AdditiveQuantumNumbers)
    (i : ℕ) : a.charge3 ∈ isospinCharges i a.baryonFlavorSum3 ↔
      ∃ m : ℤ, -(i : ℤ) ≤ m ∧ m ≤ i ∧ Even (m + i) ∧ a.GellMannNishijima m := by
  simp only [mem_isospinCharges_iff, gellMannNishijima_iff]

/-- If the baryon-number and flavour sum and the isospin permit charges in thirds, the charge set
is the arithmetic progression from the lowest to the highest charge, with step three. -/
theorem mem_isospinCharges_iff_of_even {i : ℕ} {y c : ℤ} (h : Even (y - 3 * (i : ℤ))) :
    c ∈ isospinCharges i y ↔
      (y - 3 * (i : ℤ)) / 2 ≤ c ∧ c ≤ (y + 3 * (i : ℤ)) / 2 ∧
        (c - (y - 3 * (i : ℤ)) / 2) % 3 = 0 := by
  simp only [mem_isospinCharges_iff, Int.even_iff] at h ⊢
  constructor
  · rintro ⟨m, hm₁, hm₂, hm₃, hc⟩
    omega
  · rintro ⟨hc₁, hc₂, hc₃⟩
    refine ⟨(2 * c - y) / 3, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The charge set contains `2I + 1` elements if the charges can be represented in thirds,
and is empty otherwise. -/
@[simp]
theorem card_isospinCharges (i : ℕ) (y : ℤ) :
    (isospinCharges i y).card = if Even (y - 3 * (i : ℤ)) then i + 1 else 0 := by
  unfold isospinCharges
  split_ifs
  · rw [Finset.card_image_of_injective, Finset.card_range]
    intro j j' h
    dsimp only at h
    omega
  · rfl

/-- Whenever one admissible member of an isospin multiplet exists, there are exactly `2I + 1`
possible electric charges at that isospin and baryon-number and flavour sum. -/
theorem card_isospinCharges_of_mem {i : ℕ} {y c : ℤ} (h : c ∈ isospinCharges i y) :
    (isospinCharges i y).card = i + 1 := by
  obtain ⟨m, -, -, hm, hc⟩ := mem_isospinCharges_iff.mp h
  have he : Even (y - 3 * (i : ℤ)) := by
    rw [Int.even_iff] at hm ⊢
    omega
  simp [card_isospinCharges, he]

/-- The charge set is symmetric under a sign flip: negating the baryon-number and flavour sum
negates the charges, so the charges of an antimultiplet are the negated charges of the
multiplet. -/
@[simp]
theorem mem_isospinCharges_neg_iff {i : ℕ} {y c : ℤ} :
    c ∈ isospinCharges i (-y) ↔ -c ∈ isospinCharges i y := by
  simp only [mem_isospinCharges_iff, Int.even_iff]
  constructor <;> rintro ⟨m, h₁, h₂, h₃, h₄⟩ <;> exact ⟨-m, by omega, by omega, by omega, by omega⟩

/-! ### Examples -/

-- Charged spin-zero isovector with negative parity and G-parity, as for the charged pion.
example :
    ({ charge3 := 3, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
       bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := none,
       gParity := some (-1), twoI := some 2 } : QuantumRecord).IsWellFormed := by
  decide +kernel

-- The same assignment with a charge-conjugation eigenvalue is ill formed.
example :
    ¬ ({ charge3 := 3, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
         bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := some 1,
         gParity := some (-1), twoI := some 2 } : QuantumRecord).IsWellFormed := by
  decide +kernel

-- The neutral pion has C = +1 and G = -1. Reversing G violates the isospin relation.
example :
    let q : QuantumRecord :=
      { charge3 := 0, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
        bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := some 1,
        gParity := some (-1), twoI := some 2 }
    q.IsWellFormed ∧ ¬ ({ q with gParity := some 1 }).IsWellFormed := by
  decide +kernel

-- A proton assignment is well formed, and making its spin integral violates fermion parity.
example :
    let q : QuantumRecord :=
      { charge3 := 3, baryon3 := 3, lepton := 0, strangeness := 0, charm := 0,
        bottomness := 0, topness := 0, twoJ := 1, parity := some 1, cParity := none,
        gParity := none, twoI := some 1 }
    q.IsWellFormed ∧ ¬ ({ q with twoJ := 0 }).IsWellFormed := by
  decide +kernel

-- An isovector with B + S + C + B′ + T = 0 has charges -1, 0, +1. An isodoublet with
-- B + S + C + B′ + T = 1 has charges 0, +1, as in the nucleon and positive-strangeness
-- kaon doublets.
example : isospinCharges 2 0 = {-3, 0, 3} := by decide +kernel
example : isospinCharges 1 3 = {0, 3} := by decide +kernel
example : isospinCharges 1 0 = ∅ := by decide +kernel

end EpsilonEridani.Particles.Catalogue
