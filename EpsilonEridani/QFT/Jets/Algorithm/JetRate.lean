/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering

/-!
# The `n`-jet rates of a clustering

The `n`-jet rate of a jet algorithm at a fixed cut is the fraction of events with exactly `n` jets.
On a single final state it is the observable `jetRate m R yCut n`, equal to one when the clustering
with measure `m`, recombination scheme `R` and cut `yCut` has `n` jets and to zero otherwise. The
rate of a sample of events is the average of this observable over the sample.

The rates of a final state sum to one at every cut. A final state of `N` particles has at most `N`
jets, and at least one if it is nonempty, so for nonempty input the sum runs over `1 ≤ n ≤ N`
(`sum_Icc_jetRate_eq_one`); an empty final state contributes entirely to the zero-jet bin, since
its clustering has no jets. The partial sums are the observables that select at most `k` jets
(`sum_range_succ_jetRate`). These statements hold for every clustering measure, recombination
scheme and cut, including at ties, where `jets` is one choice among the outputs of the
algorithm.

## Main definitions

* `jetRate m R yCut n`: the `n`-jet rate, as an observable on final states.

## Main statements

* `sum_range_succ_jetRate`: the rates for at most `k` jets sum to one if the final state has at
  most `k` jets, and to zero otherwise.
* `sum_range_succ_jetRate_eq_one` and `sum_Icc_jetRate_eq_one`: the rates sum to one.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
-/

public section

namespace EpsilonEridani.QFT.Jets

variable {V : Type*}

/-- The `n`-jet rate of a single final state: one if its clustering with measure `m`, scheme `R`
and cut `yCut` has exactly `n` jets, and zero otherwise. -/
noncomputable def jetRate (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (n : ℕ) : Observable V :=
  fun s => if jetMultiplicity m R yCut s = n then 1 else 0

variable {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ} {n : ℕ}
  {s : Multiset V}

theorem jetRate_def (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (n : ℕ) (s : Multiset V) :
    jetRate m R yCut n s = if jetMultiplicity m R yCut s = n then 1 else 0 :=
  (rfl)

@[simp]
theorem jetRate_eq_one_iff : jetRate m R yCut n s = 1 ↔ jetMultiplicity m R yCut s = n := by
  simp [jetRate_def]

@[simp]
theorem jetRate_eq_zero_iff : jetRate m R yCut n s = 0 ↔ jetMultiplicity m R yCut s ≠ n := by
  simp [jetRate_def]

/-- The rate for more jets than there are particles vanishes. -/
theorem jetRate_eq_zero_of_card_lt (h : s.card < n) : jetRate m R yCut n s = 0 :=
  jetRate_eq_zero_iff.2 ((jetMultiplicity_le m R yCut s).trans_lt h).ne

/-- The zero-jet rate vanishes on every nonempty final state. -/
theorem jetRate_zero_of_ne_zero (hs : s ≠ 0) : jetRate m R yCut 0 s = 0 := by
  simpa using hs

/-- The rates for at most `k` jets sum to one if the final state has at most `k` jets, and to zero
otherwise. -/
theorem sum_range_succ_jetRate (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (k : ℕ) (s : Multiset V) :
    ∑ n ∈ Finset.range (k + 1), jetRate m R yCut n s =
      if jetMultiplicity m R yCut s ≤ k then 1 else 0 := by
  simp [jetRate_def]

/-- The `n`-jet rates of a final state of at most `N` particles sum to one at every cut. -/
theorem sum_range_succ_jetRate_eq_one (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) {N : ℕ} (h : s.card ≤ N) :
    ∑ n ∈ Finset.range (N + 1), jetRate m R yCut n s = 1 := by
  rw [sum_range_succ_jetRate, ite_eq_left ((jetMultiplicity_le m R yCut s).trans h)]

/-- The rates for `1 ≤ n ≤ N` jets of a nonempty final state of at most `N` particles sum to one at
every cut. -/
theorem sum_Icc_jetRate_eq_one (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) {N : ℕ} (hs : s ≠ 0) (h : s.card ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, jetRate m R yCut n s = 1 := by
  simp [jetRate_def, Nat.one_le_iff_ne_zero, hs, (jetMultiplicity_le m R yCut s).trans h]

end EpsilonEridani.QFT.Jets
