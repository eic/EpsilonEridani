/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.QuantumRecord

/-!
# The antiparticle of a quantum-number record

The antiparticle of a species carries the opposite additive quantum numbers: electric charge,
baryon number, lepton number and the four flavour quantum numbers all change sign. Its spin and
isospin are those of the particle, and so are its charge-conjugation and G-parity eigenvalues
where these are defined. Its intrinsic parity is the particle's for a boson and the opposite for a
fermion, so it is multiplied by `(-1)^(2J)`.

This file defines negation of `AdditiveQuantumNumbers`, together with the fieldwise addition that
makes them an additive commutative group (the additive quantum numbers of a composite are the sums
over its constituents), and the antiparticle map `QuantumRecord.antiparticle`. The main results
are:

* `QuantumRecord.antiparticle_involutive`: the antiparticle map is an involution;
* `QuantumRecord.isWellFormed_antiparticle_iff`: it preserves and reflects well-formedness;
* `QuantumRecord.sameMultipletQuantumNumbers_antiparticle_iff`: it preserves and reflects having the
  same multiplet quantum numbers;
* `QuantumRecord.isFixedPt_antiparticle_iff`: a record is its own antiparticle exactly when all
  its additive quantum numbers vanish and its spin is integral or its parity is not recorded;
* `QuantumRecord.IsWellFormed.isFixedPt_antiparticle_iff`: a well-formed record is its own
  antiparticle exactly when all its additive quantum numbers vanish. The well-formedness
  hypothesis is needed: a spin-`1/2` record with vanishing additive numbers and a recorded parity
  is ill formed, and its parity changes sign.

A species is called self-conjugate when its record is a fixed point of
`QuantumRecord.antiparticle`, in the sense of `Function.IsFixedPt`. This is a condition on quantum
numbers only: a record does not determine the species, and muonium (`e⁻μ⁺`) has a fixed-point
record although antimuonium is a distinct state. Negation of the additive numbers
also maps the Gell-Mann–Nishijima relation at isospin projection `I₃` to the relation at `-I₃`.

## References

* Particle Data Group, *Review of Particle Physics* (2026), review "Quark model", for the
  sign conventions of the flavour quantum numbers and the opposite intrinsic parity of a
  fermion and its antifermion.
-/

public section

namespace EpsilonEridani.Particles.Catalogue

namespace AdditiveQuantumNumbers

/-- Negation of every additive quantum number, as for an antiparticle. -/
instance : Neg AdditiveQuantumNumbers :=
  ⟨fun a => ⟨-a.charge3, -a.baryon3, -a.lepton, -a.strangeness, -a.charm, -a.bottomness,
    -a.topness⟩⟩

variable (a : AdditiveQuantumNumbers)

@[simp] theorem charge3_neg : (-a).charge3 = -a.charge3 := (rfl)
@[simp] theorem baryon3_neg : (-a).baryon3 = -a.baryon3 := (rfl)
@[simp] theorem lepton_neg : (-a).lepton = -a.lepton := (rfl)
@[simp] theorem strangeness_neg : (-a).strangeness = -a.strangeness := (rfl)
@[simp] theorem charm_neg : (-a).charm = -a.charm := (rfl)
@[simp] theorem bottomness_neg : (-a).bottomness = -a.bottomness := (rfl)
@[simp] theorem topness_neg : (-a).topness = -a.topness := (rfl)

/-- Vanishing additive quantum numbers. -/
instance : Zero AdditiveQuantumNumbers := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Addition of every additive quantum number, as for a composite of two constituents. -/
instance : Add AdditiveQuantumNumbers :=
  ⟨fun a b => ⟨a.charge3 + b.charge3, a.baryon3 + b.baryon3, a.lepton + b.lepton,
    a.strangeness + b.strangeness, a.charm + b.charm, a.bottomness + b.bottomness,
    a.topness + b.topness⟩⟩

/-- Subtraction of every additive quantum number. -/
instance : Sub AdditiveQuantumNumbers :=
  ⟨fun a b => ⟨a.charge3 - b.charge3, a.baryon3 - b.baryon3, a.lepton - b.lepton,
    a.strangeness - b.strangeness, a.charm - b.charm, a.bottomness - b.bottomness,
    a.topness - b.topness⟩⟩

/-- Multiplication of every additive quantum number by a natural number, as for a composite of
several identical constituents. -/
instance : SMul ℕ AdditiveQuantumNumbers :=
  ⟨fun n a => ⟨n • a.charge3, n • a.baryon3, n • a.lepton, n • a.strangeness, n • a.charm,
    n • a.bottomness, n • a.topness⟩⟩

/-- Multiplication of every additive quantum number by an integer. -/
instance : SMul ℤ AdditiveQuantumNumbers :=
  ⟨fun n a => ⟨n • a.charge3, n • a.baryon3, n • a.lepton, n • a.strangeness, n • a.charm,
    n • a.bottomness, n • a.topness⟩⟩

@[simp] theorem charge3_zero : (0 : AdditiveQuantumNumbers).charge3 = 0 := (rfl)
@[simp] theorem baryon3_zero : (0 : AdditiveQuantumNumbers).baryon3 = 0 := (rfl)
@[simp] theorem lepton_zero : (0 : AdditiveQuantumNumbers).lepton = 0 := (rfl)
@[simp] theorem strangeness_zero : (0 : AdditiveQuantumNumbers).strangeness = 0 := (rfl)
@[simp] theorem charm_zero : (0 : AdditiveQuantumNumbers).charm = 0 := (rfl)
@[simp] theorem bottomness_zero : (0 : AdditiveQuantumNumbers).bottomness = 0 := (rfl)
@[simp] theorem topness_zero : (0 : AdditiveQuantumNumbers).topness = 0 := (rfl)

variable (b : AdditiveQuantumNumbers)

@[simp] theorem charge3_add : (a + b).charge3 = a.charge3 + b.charge3 := (rfl)
@[simp] theorem baryon3_add : (a + b).baryon3 = a.baryon3 + b.baryon3 := (rfl)
@[simp] theorem lepton_add : (a + b).lepton = a.lepton + b.lepton := (rfl)
@[simp] theorem strangeness_add : (a + b).strangeness = a.strangeness + b.strangeness := (rfl)
@[simp] theorem charm_add : (a + b).charm = a.charm + b.charm := (rfl)
@[simp] theorem bottomness_add : (a + b).bottomness = a.bottomness + b.bottomness := (rfl)
@[simp] theorem topness_add : (a + b).topness = a.topness + b.topness := (rfl)

@[simp] theorem charge3_sub : (a - b).charge3 = a.charge3 - b.charge3 := (rfl)
@[simp] theorem baryon3_sub : (a - b).baryon3 = a.baryon3 - b.baryon3 := (rfl)
@[simp] theorem lepton_sub : (a - b).lepton = a.lepton - b.lepton := (rfl)
@[simp] theorem strangeness_sub : (a - b).strangeness = a.strangeness - b.strangeness := (rfl)
@[simp] theorem charm_sub : (a - b).charm = a.charm - b.charm := (rfl)
@[simp] theorem bottomness_sub : (a - b).bottomness = a.bottomness - b.bottomness := (rfl)
@[simp] theorem topness_sub : (a - b).topness = a.topness - b.topness := (rfl)

variable (n : ℕ) (m : ℤ)

@[simp] theorem charge3_nsmul : (n • a).charge3 = n • a.charge3 := (rfl)
@[simp] theorem baryon3_nsmul : (n • a).baryon3 = n • a.baryon3 := (rfl)
@[simp] theorem lepton_nsmul : (n • a).lepton = n • a.lepton := (rfl)
@[simp] theorem strangeness_nsmul : (n • a).strangeness = n • a.strangeness := (rfl)
@[simp] theorem charm_nsmul : (n • a).charm = n • a.charm := (rfl)
@[simp] theorem bottomness_nsmul : (n • a).bottomness = n • a.bottomness := (rfl)
@[simp] theorem topness_nsmul : (n • a).topness = n • a.topness := (rfl)

@[simp] theorem charge3_zsmul : (m • a).charge3 = m • a.charge3 := (rfl)
@[simp] theorem baryon3_zsmul : (m • a).baryon3 = m • a.baryon3 := (rfl)
@[simp] theorem lepton_zsmul : (m • a).lepton = m • a.lepton := (rfl)
@[simp] theorem strangeness_zsmul : (m • a).strangeness = m • a.strangeness := (rfl)
@[simp] theorem charm_zsmul : (m • a).charm = m • a.charm := (rfl)
@[simp] theorem bottomness_zsmul : (m • a).bottomness = m • a.bottomness := (rfl)
@[simp] theorem topness_zsmul : (m • a).topness = m • a.topness := (rfl)

/-- The additive quantum numbers form an additive commutative group under fieldwise addition, with
the negation of the antiparticle as inverse. -/
instance : AddCommGroup AdditiveQuantumNumbers where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_mul]
  zsmul_neg' _ _ := by ext <;> simp [Int.negSucc_eq, add_mul]

/-- All additive quantum numbers vanish exactly when they are the zero of the group. This is the
simp normal form of `IsAllZero`. -/
@[simp]
theorem isAllZero_iff_eq_zero : a.IsAllZero ↔ a = 0 := by
  simp [AdditiveQuantumNumbers.ext_iff, isAllZero_iff]

/-- A set of additive quantum numbers equals its negation exactly when it vanishes. -/
theorem neg_eq_self_iff : -a = a ↔ a.IsAllZero := by
  simp only [AdditiveQuantumNumbers.ext_iff, isAllZero_iff, charge3_neg, baryon3_neg, lepton_neg,
    strangeness_neg, charm_neg, bottomness_neg, topness_neg]
  omega

@[simp]
theorem baryonFlavorSum3_neg : (-a).baryonFlavorSum3 = -a.baryonFlavorSum3 := by
  simp only [baryonFlavorSum3_def, baryon3_neg, strangeness_neg, charm_neg, bottomness_neg,
    topness_neg]
  omega

/-- The negated additive quantum numbers satisfy the Gell-Mann–Nishijima relation at an isospin
projection exactly when the original numbers satisfy it at the opposite projection. -/
@[simp]
theorem gellMannNishijima_neg (twoI3 : ℤ) :
    (-a).GellMannNishijima twoI3 ↔ a.GellMannNishijima (-twoI3) := by
  simp only [gellMannNishijima_iff, charge3_neg, baryonFlavorSum3_neg]
  omega

/-- The parity of three times the baryon number plus the lepton number does not change under
negation, so a particle and its antiparticle are both bosons or both fermions. -/
theorem odd_baryon3_add_lepton_neg :
    Odd ((-a).baryon3 + (-a).lepton) ↔ Odd (a.baryon3 + a.lepton) := by
  simp [Int.odd_add]

end AdditiveQuantumNumbers

namespace QuantumRecord

/-- The quantum-number record of the antiparticle. The additive quantum numbers are negated;
spin, isospin, C-parity and G-parity are unchanged; and parity is multiplied by `(-1)^(2J)`,
so it is reversed exactly for half-integer spin. The body is exposed so that the antiparticle of a
concrete record computes in importing modules. -/
@[expose]
def antiparticle (q : QuantumRecord) : QuantumRecord :=
  { -q.toAdditiveQuantumNumbers with
    twoJ := q.twoJ
    parity := q.parity.map ((-1) ^ q.twoJ * ·)
    cParity := q.cParity
    gParity := q.gParity
    twoI := q.twoI }

variable (q : QuantumRecord)

@[simp]
theorem toAdditiveQuantumNumbers_antiparticle :
    q.antiparticle.toAdditiveQuantumNumbers = -q.toAdditiveQuantumNumbers := (rfl)

@[simp] theorem twoJ_antiparticle : q.antiparticle.twoJ = q.twoJ := (rfl)

@[simp]
theorem parity_antiparticle : q.antiparticle.parity = q.parity.map ((-1) ^ q.twoJ * ·) := (rfl)

@[simp] theorem cParity_antiparticle : q.antiparticle.cParity = q.cParity := (rfl)
@[simp] theorem gParity_antiparticle : q.antiparticle.gParity = q.gParity := (rfl)
@[simp] theorem twoI_antiparticle : q.antiparticle.twoI = q.twoI := (rfl)

/-- For integer spin, the antiparticle has the parity of the particle. -/
theorem parity_antiparticle_of_even {q : QuantumRecord} (h : Even q.twoJ) :
    q.antiparticle.parity = q.parity := by
  simp [h.neg_one_pow]

/-- For half-integer spin, the antiparticle has the opposite parity. -/
theorem parity_antiparticle_of_odd {q : QuantumRecord} (h : Odd q.twoJ) :
    q.antiparticle.parity = q.parity.map (-·) := by
  simp [h.neg_one_pow]

/-- The antiparticle of the antiparticle is the particle. -/
@[simp]
theorem antiparticle_antiparticle : q.antiparticle.antiparticle = q := by
  ext <;> simp [Option.map_map, Function.comp_def, ← mul_assoc, ← mul_pow]

/-- Taking the antiparticle is an involution on records. -/
theorem antiparticle_involutive : Function.Involutive antiparticle :=
  antiparticle_antiparticle

theorem antiparticle_injective : Function.Injective antiparticle :=
  antiparticle_involutive.injective

@[simp]
theorem antiparticle_inj {q r : QuantumRecord} : q.antiparticle = r.antiparticle ↔ q = r :=
  antiparticle_injective.eq_iff

/-- A record is well formed exactly when its antiparticle record is. -/
@[simp]
theorem isWellFormed_antiparticle_iff : q.antiparticle.IsWellFormed ↔ q.IsWellFormed := by
  simp only [isWellFormed_iff, toAdditiveQuantumNumbers_antiparticle,
    AdditiveQuantumNumbers.odd_baryon3_add_lepton_neg]
  simp

/-- The antiparticle of a well-formed record is well formed. -/
theorem IsWellFormed.antiparticle {q : QuantumRecord} (h : q.IsWellFormed) :
    q.antiparticle.IsWellFormed :=
  (isWellFormed_antiparticle_iff q).mpr h

/-- Two records have the same multiplet quantum numbers exactly when their antiparticle records
do. -/
@[simp]
theorem sameMultipletQuantumNumbers_antiparticle_iff {q r : QuantumRecord} :
    q.antiparticle.SameMultipletQuantumNumbers r.antiparticle ↔
      q.SameMultipletQuantumNumbers r := by
  have key : ∀ {q r : QuantumRecord}, q.SameMultipletQuantumNumbers r →
      q.antiparticle.SameMultipletQuantumNumbers r.antiparticle := fun h => by
    simp [sameMultipletQuantumNumbers_iff, h.twoJ_eq, h.parity_eq, h.twoI_eq, h.baryon3_eq,
      h.lepton_eq, h.strangeness_eq, h.charm_eq, h.bottomness_eq, h.topness_eq]
  exact ⟨fun h => by simpa using key h, key⟩

/-- A record that is its own antiparticle has vanishing additive quantum numbers. -/
theorem isAllZero_of_isFixedPt_antiparticle {q : QuantumRecord}
    (h : Function.IsFixedPt antiparticle q) : q.toAdditiveQuantumNumbers.IsAllZero := by
  rw [← AdditiveQuantumNumbers.neg_eq_self_iff, ← toAdditiveQuantumNumbers_antiparticle,
    h.eq]

/-- A record is its own antiparticle exactly when all its additive quantum numbers vanish and
its parity is unchanged, that is, its spin is integral or it has no recorded parity. -/
theorem isFixedPt_antiparticle_iff :
    Function.IsFixedPt antiparticle q ↔
      q.toAdditiveQuantumNumbers.IsAllZero ∧ (Even q.twoJ ∨ q.parity = none) := by
  refine ⟨fun h => ⟨isAllZero_of_isFixedPt_antiparticle h, ?_⟩, fun ⟨hz, hp⟩ => ?_⟩
  · have hpar := congrArg QuantumRecord.parity h.eq
    rw [parity_antiparticle] at hpar
    rcases hq : q.parity with _ | p
    · exact Or.inr rfl
    · rw [hq, Option.map_some, Option.some_inj, mul_eq_right] at hpar
      exact Or.inl ((neg_one_pow_eq_one_iff_even (by decide)).mp hpar)
  · have ha := (AdditiveQuantumNumbers.neg_eq_self_iff _).mpr hz
    have hpar : q.antiparticle.parity = q.parity := by
      rcases hp with he | hn
      · exact parity_antiparticle_of_even he
      · simp [hn]
    ext <;> simp_all [AdditiveQuantumNumbers.ext_iff]

/-- A well-formed record is its own antiparticle exactly when all its additive quantum numbers
vanish. -/
theorem IsWellFormed.isFixedPt_antiparticle_iff {q : QuantumRecord} (h : q.IsWellFormed) :
    Function.IsFixedPt QuantumRecord.antiparticle q ↔ q.toAdditiveQuantumNumbers.IsAllZero := by
  rw [QuantumRecord.isFixedPt_antiparticle_iff, and_iff_left_iff_imp]
  intro hz
  obtain ⟨-, hb, hl, -⟩ := (AdditiveQuantumNumbers.isAllZero_iff _).mp hz
  left
  rw [← Nat.not_odd_iff_even, h.odd_twoJ_iff, hb, hl]
  decide

end QuantumRecord

/-! ### Examples -/

-- The antiparticle of a proton record has negative charge and baryon number and, as for a
-- spin-`1/2` fermion, negative parity; it is well formed.
example :
    let p : QuantumRecord :=
      { charge3 := 3, baryon3 := 3, lepton := 0, strangeness := 0, charm := 0,
        bottomness := 0, topness := 0, twoJ := 1, parity := some 1, cParity := none,
        gParity := none, twoI := some 1 }
    p.antiparticle =
      { charge3 := -3, baryon3 := -3, lepton := 0, strangeness := 0, charm := 0,
        bottomness := 0, topness := 0, twoJ := 1, parity := some (-1), cParity := none,
        gParity := none, twoI := some 1 } ∧ p.antiparticle.IsWellFormed := by
  decide +kernel

-- The neutral pion record is its own antiparticle.
example :
    Function.IsFixedPt QuantumRecord.antiparticle
      { charge3 := 0, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
        bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := some 1,
        gParity := some (-1), twoI := some 2 } := by
  decide +kernel

-- The well-formedness hypothesis of `IsWellFormed.isFixedPt_antiparticle_iff` is needed: this
-- record has vanishing additive numbers and half-integer spin, so it is ill formed, and the
-- antiparticle map reverses its parity.
example :
    let q : QuantumRecord :=
      { charge3 := 0, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
        bottomness := 0, topness := 0, twoJ := 1, parity := some 1, cParity := none,
        gParity := none, twoI := none }
    q.toAdditiveQuantumNumbers.IsAllZero ∧ ¬ q.IsWellFormed ∧
      ¬ Function.IsFixedPt QuantumRecord.antiparticle q := by
  decide +kernel

end EpsilonEridani.Particles.Catalogue
