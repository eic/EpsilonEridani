/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Antiparticle
import Mathlib.Tactic.IntervalCases

/-!
# The flavour content of a Monte Carlo particle number

The Monte Carlo particle numbering scheme of the Particle Data Group gives every particle an
integer code, positive for a particle and negative for its antiparticle. For the quarks, leptons and
gauge and Higgs bosons the code is a small integer from a list. For a hadron it is a string of
decimal digits `n nᵣ n_L n_q1 n_q2 n_q3 n_J`, read from the left: the quark digits `n_q1 n_q2 n_q3`
name the valence quark content, and the last digit is `n_J = 2J + 1`. This file reads the additive
quantum numbers and the doubled spin off a code.

`MonteCarloNumber.flavor k` is the *flavour assignment*: the electric charge and baryon number in
thirds, the lepton number, and the four flavour quantum numbers of the particle with code `k`, as
an `AdditiveQuantumNumbers`. It is defined exactly on

* the quark codes `1` to `6` (`d u s c b t`): baryon number one third, charge `-1/3` for `d s b`
  and `2/3` for `u c t`, and for each of `s c b t` a flavour quantum number of magnitude one with
  the sign of its charge (`MonteCarloNumber.quarkFlavor`);
* the lepton codes `11` to `16` (`e⁻ νₑ μ⁻ ν_μ τ⁻ ν_τ`): lepton number one, and charge `-1` for the
  odd codes and `0` for the even ones;
* the gauge and Higgs boson codes `21` to `25` (`g γ Z W⁺ h`): all numbers zero but the charge `+1`
  of the `W⁺`;
* the ordinary meson codes (`MonteCarloNumber.IsMesonCode`): `n = 0`, `n_q1 = 0`,
  `1 ≤ n_q3 ≤ n_q2 ≤ 6` and `n_J` odd. The positive code is the meson containing the quark `q₂` and
  the antiquark of `q₃` when `n_q2` is even (an up-type quark, as in `D⁺ = 411 = c dbar`), and the
  antiquark of `q₂` and the quark `q₃` when `n_q2` is odd (a down-type quark, as in
  `K⁺ = 321 = u sbar`);
* the ordinary baryon codes (`MonteCarloNumber.IsBaryonCode`): `n = 0`, three quark digits between
  `1` and `6` and `n_J` even and nonzero. The positive code is the baryon `q₁ q₂ q₃`. The order of
  the quark digits varies between multiplets (`Λ = 3122` and `Σ⁰ = 3212`) and does not affect the
  additive numbers;
* the negatives of all of these, with the negated numbers (`MonteCarloNumber.flavor_neg`).

It is undefined on every other code. In particular it is undefined on `130` and `310`, the codes of
the neutral-kaon mass eigenstates `K⁰_L` and `K⁰_S`: these are not eigenstates of strangeness,
and the scheme marks them with `n_J = 0`. Codes flagged with a leading digit `n ≠ 0` (states beyond
the Standard Model, mesons not yet assigned within the quark model, user codes) and the nine- and
ten-digit codes of multiquark states and nuclei are outside the domain as well. The domain is
characterised in `MonteCarloNumber.isSome_flavor_iff`, which makes it decidable.

`MonteCarloNumber.twoJ k` is the doubled spin `n_J - 1` of an ordinary meson or baryon code. On
every code where both are defined the doubled spin is odd exactly when three times the baryon number
plus the lepton number is odd, which is the spin and fermion-number condition of
`QuantumRecord.IsWellFormed`; for the quark and lepton codes, which have spin one half, three times
the baryon number plus the lepton number is odd.

A meson code with equal quark digits, such as `111` for the `π⁰` or `443` for the `J/ψ`, has
vanishing additive numbers (`MonteCarloNumber.mesonFlavor_eq_zero`), so a well-formed record
carrying them is its own antiparticle record
(`QuantumRecord.IsWellFormed.isFixedPt_antiparticle_iff`). The scheme uses no negative code for
such a meson, in agreement with `Table.species`, which returns nothing at the negated key of a
self-conjugate species; the flavour assignment at the unused negative code is the same zero.

## Main definitions

* `MonteCarloNumber.quarkFlavor`: the additive quantum numbers of the quark of a given flavour code.
* `MonteCarloNumber.IsMesonCode`, `MonteCarloNumber.IsBaryonCode`: the ordinary meson and baryon
  codes, as natural numbers.
* `MonteCarloNumber.flavor`: the flavour assignment, a partial map from codes to
  `AdditiveQuantumNumbers`.
* `MonteCarloNumber.twoJ`: the doubled spin of a meson or baryon code.

## Main statements

* `MonteCarloNumber.flavor_neg`, `MonteCarloNumber.twoJ_neg`: negating the code negates the
  additive numbers and keeps the spin, in agreement with `QuantumRecord.antiparticle`
  (`MonteCarloNumber.flavor_neg_of_flavor_eq_some`).
* `MonteCarloNumber.isSome_flavor_iff`, `MonteCarloNumber.isSome_twoJ_iff`: the domains, and
  `MonteCarloNumber.flavor_eq_some_iff`, `MonteCarloNumber.twoJ_eq_some_iff` the values.
* `MonteCarloNumber.odd_twoJ_iff_of_flavor_eq_some`: the spin and fermion-number condition on the
  common domain; `MonteCarloNumber.isWellFormed_iff_of_flavor_eq_some_of_twoJ_eq_some` the
  well-formedness of any record carrying the decoded values, and
  `MonteCarloNumber.isWellFormed_of_flavor_eq_some_of_twoJ_eq_some` the well-formed record they
  give;
  `MonteCarloNumber.odd_baryon3_add_lepton_of_quark_or_lepton_of_flavor_eq_some` for the quark and
  lepton codes.

## Implementation notes

The digits are read with `/` and `%` by powers of ten rather than through `Nat.digits`, and every
definition is exposed, so that the flavour assignment and the spin of a concrete code are evaluated
by `decide +kernel`.

## References

* Particle Data Group, *Review of Particle Physics* (2026), review "Monte Carlo particle numbering
  scheme" (A. Buckley, F. Krauss, S. Navas and P. Richardson).
* Particle Data Group, *Review of Particle Physics* (2026), review "Quark model", for the quark
  quantum numbers.
-/

public section

namespace EpsilonEridani.Particles.Catalogue

namespace MonteCarloNumber

/-! ### Digits and the quark values -/

-- The digit accessors, the code predicates and the flavour assignment are exposed so that the
-- flavour assignment and the spin of a concrete code compute in importing modules.
@[expose] section

/-- The last decimal digit `n_J = 2J + 1` of a hadron code. -/
def nJ (n : ℕ) : ℕ := n % 10

/-- The second decimal digit from the right, the quark digit `n_q3` of a hadron code. -/
def nq3 (n : ℕ) : ℕ := n / 10 % 10

/-- The third decimal digit from the right, the quark digit `n_q2` of a hadron code. -/
def nq2 (n : ℕ) : ℕ := n / 100 % 10

/-- The fourth decimal digit from the right, the quark digit `n_q1` of a hadron code; it is zero
for a meson. -/
def nq1 (n : ℕ) : ℕ := n / 1000 % 10

/-- The additive quantum numbers of the quark with flavour code `q`, for `1 ≤ q ≤ 6`: `d u s c b t`
in this order. Each has baryon number one third; the down-type quarks `d s b` have charge `-1/3`
and the up-type quarks `u c t` charge `2/3`; and the quarks `s c b t` carry strangeness `-1`,
charm `+1`, bottomness `-1` and topness `+1` respectively. Every other `q` is given zero, and
`quarkFlavor` is only used at quark digits between `1` and `6`. -/
def quarkFlavor : ℕ → AdditiveQuantumNumbers
  | 1 => ⟨-1, 1, 0, 0, 0, 0, 0⟩
  | 2 => ⟨2, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨-1, 1, 0, -1, 0, 0, 0⟩
  | 4 => ⟨2, 1, 0, 0, 1, 0, 0⟩
  | 5 => ⟨-1, 1, 0, 0, 0, -1, 0⟩
  | 6 => ⟨2, 1, 0, 0, 0, 0, 1⟩
  | _ => 0

/-- An ordinary meson code: at most six digits, so that the leading digit `n` vanishes; the digit
`n_q1` is zero; the quark digits satisfy `1 ≤ n_q3 ≤ n_q2 ≤ 6`; and `n_J = 2J + 1` is odd. -/
def IsMesonCode (n : ℕ) : Prop :=
  n < 10 ^ 6 ∧ nq1 n = 0 ∧ 1 ≤ nq3 n ∧ nq3 n ≤ nq2 n ∧ nq2 n ≤ 6 ∧ nJ n % 2 = 1

instance : DecidablePred IsMesonCode := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- An ordinary baryon code: at most six digits, so that the leading digit `n` vanishes; the three
quark digits are between `1` and `6`; and `n_J = 2J + 1` is even and nonzero. -/
def IsBaryonCode (n : ℕ) : Prop :=
  n < 10 ^ 6 ∧ 1 ≤ nq1 n ∧ nq1 n ≤ 6 ∧ 1 ≤ nq2 n ∧ nq2 n ≤ 6 ∧ 1 ≤ nq3 n ∧ nq3 n ≤ 6 ∧
    nJ n % 2 = 0 ∧ nJ n ≠ 0

instance : DecidablePred IsBaryonCode := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The additive quantum numbers of the meson with positive code `n`: the quark `q₂` and the
antiquark of `q₃` when `n_q2` is even, the antiquark of `q₂` and the quark `q₃` when it is odd. -/
def mesonFlavor (n : ℕ) : AdditiveQuantumNumbers :=
  if nq2 n % 2 = 0 then quarkFlavor (nq2 n) - quarkFlavor (nq3 n)
  else quarkFlavor (nq3 n) - quarkFlavor (nq2 n)

/-- The additive quantum numbers of the baryon with positive code `n`: the sum over its three
quarks. -/
def baryonFlavor (n : ℕ) : AdditiveQuantumNumbers :=
  quarkFlavor (nq1 n) + quarkFlavor (nq2 n) + quarkFlavor (nq3 n)

/-- The additive quantum numbers of the lepton with code `n`, for `11 ≤ n ≤ 16`: lepton number one,
and charge `-1` for the odd codes `e⁻ μ⁻ τ⁻` and zero for the neutrinos. -/
def leptonFlavor (n : ℕ) : AdditiveQuantumNumbers :=
  ⟨if n % 2 = 1 then -3 else 0, 0, 1, 0, 0, 0, 0⟩

/-- The additive quantum numbers of the gauge or Higgs boson with code `n`, for `21 ≤ n ≤ 25`: all
zero, except the charge `+1` of the `W⁺`, code `24`. -/
def bosonFlavor (n : ℕ) : AdditiveQuantumNumbers :=
  if n = 24 then ⟨3, 0, 0, 0, 0, 0, 0⟩ else 0

/-- The flavour assignment at a positive code, or at the absolute value of a code: the additive
quantum numbers of the particle (not the antiparticle) the code names, where the scheme determines
them. -/
def particleFlavor (n : ℕ) : Option AdditiveQuantumNumbers :=
  if 1 ≤ n ∧ n ≤ 6 then some (quarkFlavor n)
  else if 11 ≤ n ∧ n ≤ 16 then some (leptonFlavor n)
  else if 21 ≤ n ∧ n ≤ 25 then some (bosonFlavor n)
  else if IsMesonCode n then some (mesonFlavor n)
  else if IsBaryonCode n then some (baryonFlavor n)
  else none

/-- The flavour assignment of the Monte Carlo numbering scheme: the additive quantum numbers of
the particle with code `k`, negated for a negative code, which names the antiparticle. It is `none`
on every code outside the quark, lepton, gauge-boson, ordinary meson and ordinary baryon codes and
their negatives, including the neutral-kaon mass eigenstates `130` and `310`. -/
def flavor (k : ℤ) : Option AdditiveQuantumNumbers :=
  (particleFlavor k.natAbs).map fun a => if k < 0 then -a else a

/-- The doubled spin `2J = n_J - 1` of the hadron with code `k`, for an ordinary meson or baryon
code or its negative, and `none` for every other code. -/
def twoJ (k : ℤ) : Option ℕ :=
  if IsMesonCode k.natAbs ∨ IsBaryonCode k.natAbs then some (nJ k.natAbs - 1) else none

end

/-! ### Basic properties -/

theorem isMesonCode_iff (n : ℕ) : IsMesonCode n ↔
    n < 10 ^ 6 ∧ nq1 n = 0 ∧ 1 ≤ nq3 n ∧ nq3 n ≤ nq2 n ∧ nq2 n ≤ 6 ∧ nJ n % 2 = 1 := Iff.rfl

theorem isBaryonCode_iff (n : ℕ) : IsBaryonCode n ↔
    n < 10 ^ 6 ∧ 1 ≤ nq1 n ∧ nq1 n ≤ 6 ∧ 1 ≤ nq2 n ∧ nq2 n ≤ 6 ∧ 1 ≤ nq3 n ∧ nq3 n ≤ 6 ∧
      nJ n % 2 = 0 ∧ nJ n ≠ 0 := Iff.rfl

/-- Every quark has baryon number one third. -/
theorem baryon3_quarkFlavor {q : ℕ} (h₁ : 1 ≤ q) (h₂ : q ≤ 6) : (quarkFlavor q).baryon3 = 1 := by
  interval_cases q <;> rfl

/-- A quark has no lepton number. -/
@[simp]
theorem lepton_quarkFlavor (q : ℕ) : (quarkFlavor q).lepton = 0 := by
  unfold quarkFlavor
  split <;> rfl

/-- A meson has baryon number zero. -/
theorem baryon3_mesonFlavor {n : ℕ} (h : IsMesonCode n) : (mesonFlavor n).baryon3 = 0 := by
  obtain ⟨-, -, h₃, h₃₂, h₂, -⟩ := h
  unfold mesonFlavor
  split <;> simp [baryon3_quarkFlavor, h₃, h₂, h₃.trans h₃₂, h₃₂.trans h₂]

/-- A meson has no lepton number. -/
@[simp]
theorem lepton_mesonFlavor (n : ℕ) : (mesonFlavor n).lepton = 0 := by
  unfold mesonFlavor
  split <;> simp

/-- A baryon has baryon number one, three in thirds. -/
theorem baryon3_baryonFlavor {n : ℕ} (h : IsBaryonCode n) : (baryonFlavor n).baryon3 = 3 := by
  obtain ⟨-, h₁, h₁', h₂, h₂', h₃, h₃', -⟩ := h
  simp [baryonFlavor, baryon3_quarkFlavor, *]

/-- A baryon has no lepton number. -/
@[simp]
theorem lepton_baryonFlavor (n : ℕ) : (baryonFlavor n).lepton = 0 := by
  simp [baryonFlavor]

/-- A meson code with equal quark digits, such as that of the `π⁰` or the `J/ψ`, has vanishing
additive quantum numbers. -/
theorem mesonFlavor_eq_zero {n : ℕ} (h : nq2 n = nq3 n) : mesonFlavor n = 0 := by
  simp [mesonFlavor, h]

/-- No quark, lepton or gauge-boson code is a meson code. -/
private theorem not_isMesonCode_of_le_twentyFive {n : ℕ} (h : n ≤ 25) : ¬ IsMesonCode n := by
  simp only [isMesonCode_iff, nq1, nq2, nq3, nJ]
  omega

/-- No quark, lepton or gauge-boson code is a baryon code. -/
private theorem not_isBaryonCode_of_le_twentyFive {n : ℕ} (h : n ≤ 25) : ¬ IsBaryonCode n := by
  simp only [isBaryonCode_iff, nq1, nq2, nq3, nJ]
  omega

/-- The flavour assignment of the particle at a nonnegative code. -/
@[simp]
theorem flavor_natCast (n : ℕ) : flavor n = particleFlavor n := by
  simp [flavor, (Int.natCast_nonneg n).not_gt]

/-- The flavour assignment commutes with negation of the code: the negative of a code names the
antiparticle, whose additive quantum numbers are negated. -/
@[simp]
theorem flavor_neg (k : ℤ) : flavor (-k) = (flavor k).map Neg.neg := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [flavor, Int.natAbs_neg, Option.map_map]
    congr 1
    funext a
    simp [hk, hk.le]
  · simp [flavor, show particleFlavor 0 = none by decide +kernel]
  · simp only [flavor, Int.natAbs_neg, Option.map_map]
    congr 1
    funext a
    simp [hk, hk.not_gt]

/-- The flavour assignment agrees with the antiparticle map: if a record carries the additive
numbers of the code `k`, its antiparticle record carries those of `-k`. -/
theorem flavor_neg_of_flavor_eq_some {k : ℤ} {q : QuantumRecord}
    (h : flavor k = some q.toAdditiveQuantumNumbers) :
    flavor (-k) = some q.antiparticle.toAdditiveQuantumNumbers := by
  simp [h]

/-- The flavour assignment at a code is that at its absolute value, negated exactly for a negative
code. -/
theorem flavor_eq_some_iff {k : ℤ} {a : AdditiveQuantumNumbers} :
    flavor k = some a ↔
      ∃ b, particleFlavor k.natAbs = some b ∧ ((0 ≤ k ∧ a = b) ∨ (k < 0 ∧ a = -b)) := by
  simp only [flavor, Option.map_eq_some_iff]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  by_cases hk : k < 0 <;> simp [hk, eq_comm, Int.not_lt.mp]

/-- The value of the spin decoder: `n_J - 1` at an ordinary meson or baryon code or at its
negative. -/
theorem twoJ_eq_some_iff {k : ℤ} {j : ℕ} : twoJ k = some j ↔
    (IsMesonCode k.natAbs ∨ IsBaryonCode k.natAbs) ∧ j = nJ k.natAbs - 1 := by
  simp only [twoJ]
  split_ifs <;> simp_all [eq_comm]

/-- Negating a code does not change its doubled spin. -/
@[simp]
theorem twoJ_neg (k : ℤ) : twoJ (-k) = twoJ k := by
  ext j
  simp [twoJ_eq_some_iff]

/-! ### Values at each kind of code -/

/-- The flavour assignment at a quark code `1` to `6`. -/
theorem particleFlavor_of_quark {n : ℕ} (h₁ : 1 ≤ n) (h₂ : n ≤ 6) :
    particleFlavor n = some (quarkFlavor n) := by
  simp [particleFlavor, h₁, h₂]

/-- The flavour assignment at a lepton code `11` to `16`. -/
theorem particleFlavor_of_lepton {n : ℕ} (h₁ : 11 ≤ n) (h₂ : n ≤ 16) :
    particleFlavor n = some (leptonFlavor n) := by
  simp [particleFlavor, h₁, h₂, show ¬ n ≤ 6 by omega]

/-- The flavour assignment at a gauge or Higgs boson code `21` to `25`. -/
theorem particleFlavor_of_boson {n : ℕ} (h₁ : 21 ≤ n) (h₂ : n ≤ 25) :
    particleFlavor n = some (bosonFlavor n) := by
  simp [particleFlavor, h₁, h₂, show ¬ n ≤ 6 by omega, show ¬ n ≤ 16 by omega]

/-- The flavour assignment at an ordinary meson code. -/
theorem particleFlavor_of_isMesonCode {n : ℕ} (h : IsMesonCode n) :
    particleFlavor n = some (mesonFlavor n) := by
  have h25 : ¬ n ≤ 25 := fun h' => not_isMesonCode_of_le_twentyFive h' h
  simp [particleFlavor, h, h25, show ¬ n ≤ 6 by omega, show ¬ n ≤ 16 by omega]

/-- The flavour assignment at an ordinary baryon code. -/
theorem particleFlavor_of_isBaryonCode {n : ℕ} (h : IsBaryonCode n) :
    particleFlavor n = some (baryonFlavor n) := by
  have h25 : ¬ n ≤ 25 := fun h' => not_isBaryonCode_of_le_twentyFive h' h
  have hm : ¬ IsMesonCode n := fun hm => by
    simp only [isMesonCode_iff, isBaryonCode_iff] at hm h
    omega
  simp [particleFlavor, h, hm, h25, show ¬ n ≤ 6 by omega, show ¬ n ≤ 16 by omega]

/-! ### The domains -/

/-- The domain of the flavour assignment: the codes whose absolute value is a quark, lepton, gauge
or Higgs boson, ordinary meson or ordinary baryon code. Each alternative is decidable. -/
theorem isSome_flavor_iff (k : ℤ) : (flavor k).isSome ↔
    (1 ≤ k.natAbs ∧ k.natAbs ≤ 6) ∨ (11 ≤ k.natAbs ∧ k.natAbs ≤ 16) ∨
      (21 ≤ k.natAbs ∧ k.natAbs ≤ 25) ∨ IsMesonCode k.natAbs ∨ IsBaryonCode k.natAbs := by
  simp only [flavor, Option.isSome_map, particleFlavor]
  split_ifs <;> simp_all

/-- The domain of the spin decoder: the ordinary meson and baryon codes and their negatives. -/
theorem isSome_twoJ_iff (k : ℤ) : (twoJ k).isSome ↔
    IsMesonCode k.natAbs ∨ IsBaryonCode k.natAbs := by
  simp [Option.isSome_iff_exists, twoJ_eq_some_iff]

/-- The spin decoder is defined only where the flavour assignment is. -/
theorem isSome_flavor_of_isSome_twoJ {k : ℤ} (h : (twoJ k).isSome) : (flavor k).isSome :=
  (isSome_flavor_iff k).mpr (Or.inr (Or.inr (Or.inr ((isSome_twoJ_iff k).mp h))))

/-! ### Spin and fermion number -/

/-- The spin and fermion-number condition at an ordinary meson or baryon code. -/
private theorem odd_nJ_sub_one_iff_of_particleFlavor_eq_some {n : ℕ} {a : AdditiveQuantumNumbers}
    (ha : particleFlavor n = some a) (hcode : IsMesonCode n ∨ IsBaryonCode n) :
    Odd (nJ n - 1) ↔ Odd (a.baryon3 + a.lepton) := by
  rcases hcode with hm | hB
  · rw [particleFlavor_of_isMesonCode hm, Option.some_inj] at ha
    subst ha
    have hJ := hm.2.2.2.2.2
    simp only [baryon3_mesonFlavor hm, lepton_mesonFlavor, Nat.odd_iff, Int.odd_iff]
    omega
  · rw [particleFlavor_of_isBaryonCode hB, Option.some_inj] at ha
    subst ha
    obtain ⟨hJ, hJ₀⟩ := hB.2.2.2.2.2.2.2
    simp only [baryon3_baryonFlavor hB, lepton_baryonFlavor, Nat.odd_iff, Int.odd_iff]
    omega

/-- On every code where both the flavour assignment and the spin decoder are defined, the doubled
spin is odd exactly when three times the baryon number plus the lepton number is odd: mesons have
integer spin and baryons half-integer spin. -/
theorem odd_twoJ_iff_of_flavor_eq_some {k : ℤ} {a : AdditiveQuantumNumbers} {j : ℕ}
    (ha : flavor k = some a) (hj : twoJ k = some j) : Odd j ↔ Odd (a.baryon3 + a.lepton) := by
  obtain ⟨hcode, rfl⟩ := twoJ_eq_some_iff.mp hj
  obtain ⟨b, hb, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := flavor_eq_some_iff.mp ha
  · exact odd_nJ_sub_one_iff_of_particleFlavor_eq_some hb hcode
  · rw [AdditiveQuantumNumbers.odd_baryon3_add_lepton_neg]
    exact odd_nJ_sub_one_iff_of_particleFlavor_eq_some hb hcode

/-- A record carrying the additive numbers and the doubled spin a code determines satisfies the
spin and fermion-number condition, so it is well formed exactly when its charge-conjugation,
G-parity and isospin entries satisfy the remaining conditions of `QuantumRecord.IsWellFormed`. -/
theorem isWellFormed_iff_of_flavor_eq_some_of_twoJ_eq_some {k : ℤ} {q : QuantumRecord}
    (ha : flavor k = some q.toAdditiveQuantumNumbers) (hj : twoJ k = some q.twoJ) :
    q.IsWellFormed ↔
      (q.cParity.isSome → q.toAdditiveQuantumNumbers.IsAllZero) ∧
        (q.gParity.isSome → q.twoI.isSome ∧ q.baryon3 = 0 ∧ q.lepton = 0 ∧
          q.strangeness = 0 ∧ q.charm = 0 ∧ q.bottomness = 0 ∧ q.topness = 0) ∧
        (∀ c ∈ q.cParity, ∀ g ∈ q.gParity, ∀ i ∈ q.twoI, Even i ∧ g = c * (-1) ^ (i / 2)) := by
  simp only [QuantumRecord.isWellFormed_iff, odd_twoJ_iff_of_flavor_eq_some ha hj, iff_self,
    and_true]

/-- The record with the additive numbers and the doubled spin a code determines, and no parity,
charge-conjugation, G-parity or isospin recorded, is well formed. -/
theorem isWellFormed_of_flavor_eq_some_of_twoJ_eq_some {k : ℤ} {a : AdditiveQuantumNumbers}
    {j : ℕ} (ha : flavor k = some a) (hj : twoJ k = some j) :
    ({ a with twoJ := j, parity := none, cParity := none, gParity := none, twoI := none } :
      QuantumRecord).IsWellFormed :=
  (isWellFormed_iff_of_flavor_eq_some_of_twoJ_eq_some ha hj).mpr (by simp)

/-- At a quark or lepton code, which has spin one half, three times the baryon number plus the
lepton number is odd. -/
theorem odd_baryon3_add_lepton_of_quark_or_lepton_of_flavor_eq_some {k : ℤ}
    {a : AdditiveQuantumNumbers}
    (hk : (1 ≤ k.natAbs ∧ k.natAbs ≤ 6) ∨ (11 ≤ k.natAbs ∧ k.natAbs ≤ 16))
    (ha : flavor k = some a) : Odd (a.baryon3 + a.lepton) := by
  obtain ⟨b, hb, hab⟩ := flavor_eq_some_iff.mp ha
  have hodd : Odd (b.baryon3 + b.lepton) := by
    rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [particleFlavor_of_quark h₁ h₂, Option.some_inj] at hb
      simp [← hb, baryon3_quarkFlavor h₁ h₂]
    · rw [particleFlavor_of_lepton h₁ h₂, Option.some_inj] at hb
      simp [← hb, leptonFlavor]
  rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hodd
  · rwa [AdditiveQuantumNumbers.odd_baryon3_add_lepton_neg]

/-! ### Examples -/

-- The proton, `2212 = uud`: charge `+1`, baryon number one, spin one half.
example : flavor 2212 = some ⟨3, 3, 0, 0, 0, 0, 0⟩ ∧ twoJ 2212 = some 1 := by
  decide +kernel

-- The antiproton has the negated additive numbers and the same spin.
example : flavor (-2212) = some ⟨-3, -3, 0, 0, 0, 0, 0⟩ ∧ twoJ (-2212) = some 1 := by
  decide +kernel

-- The `Λ`, `3122 = uds`, and the `Σ⁰`, `3212`: the order of the quark digits does not matter.
example : flavor 3122 = some ⟨0, 3, 0, -1, 0, 0, 0⟩ ∧ flavor 3212 = flavor 3122 := by
  decide +kernel

-- The vector meson `K*(892)⁺`, `323 = u sbar`: charge `+1`, strangeness `+1`, spin one.
example : flavor 323 = some ⟨3, 0, 0, 1, 0, 0, 0⟩ ∧ twoJ 323 = some 2 := by
  decide +kernel

-- The `D⁺`, `411 = c dbar`, and the `B⁺`, `521 = u bbar`: an even `n_q2` is a quark, an odd one an
-- antiquark.
example : flavor 411 = some ⟨3, 0, 0, 0, 1, 0, 0⟩ ∧ flavor 521 = some ⟨3, 0, 0, 0, 0, 1, 0⟩ := by
  decide +kernel

-- The `J/ψ`, `443 = c cbar`, has vanishing additive numbers and spin one; so does the
-- `χ_c1(1P)`, `20443`.
example : flavor 443 = some 0 ∧ twoJ 443 = some 2 ∧ flavor 20443 = some 0 ∧
    twoJ 20443 = some 2 := by
  decide +kernel

-- The electron and the `W⁻`; neither has a spin from the decoder.
example : flavor 11 = some ⟨-3, 0, 1, 0, 0, 0, 0⟩ ∧ flavor (-24) = some ⟨-3, 0, 0, 0, 0, 0, 0⟩ ∧
    twoJ 11 = none ∧ twoJ (-24) = none := by
  decide +kernel

-- The neutral-kaon mass eigenstates `K⁰_L = 130` and `K⁰_S = 310` have no flavour assignment, while
-- the strangeness eigenstate `K⁰ = 311 = d sbar` has strangeness `+1`.
example : flavor 130 = none ∧ flavor 310 = none ∧ flavor 311 = some ⟨0, 0, 0, 1, 0, 0, 0⟩ := by
  decide +kernel

-- A diquark code, `2101 = (ud)₀`, and the `f₀(980)` and `χ_c1(3872)`, flagged `9010221` and
-- `9920443`, are outside the domain.
example : flavor 2101 = none ∧ flavor 9010221 = none ∧ flavor 9920443 = none := by
  decide +kernel

end MonteCarloNumber

end EpsilonEridani.Particles.Catalogue
