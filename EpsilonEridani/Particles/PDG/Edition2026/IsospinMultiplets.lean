/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.PDG.Edition2026.Catalogue

/-!
# Isospin multiplets of the pinned 2026 catalogue

The catalogue of the 2026 *Review of Particle Physics* stores the charge states of a hadron as
separate entries. This file lists, up to charge conjugation, the isospin multiplets of isospin at
least one half all of whose charge states the catalogue contains, and compares the masses within
each.

`isospinMultiplets` gives each multiplet as the list of its Monte Carlo numbers in order of
increasing charge. The negative member of a light-meson triplet is the antiparticle of the positive
one, and is addressed by the negated number. A multiplet that is not closed under charge
conjugation is represented by its stored members, the particles. The conjugate multiplet, such as
`{-321, -311}` for the kaons, is not listed. It is a multiplet by
`Catalogue.Table.IsIsospinMultiplet.neg`; its members have the same masses
(`Catalogue.Table.massThreeWay_neg`) and the opposite charges, so its mass ordering in charge is the
opposite one.

The grouping into multiplets follows the names in the source, since quantum numbers alone do not
tell a state from an excitation of it. What is proved is that every list satisfies the multiplet
condition `Catalogue.Table.IsIsospinMultiplet`, that no number is listed twice, and that the only
stored entries of nonzero isospin left out are five whose partners the source does not list. An
entry of isospin zero is a multiplet by itself.

The mass splittings are reported by the three-way comparison `Catalogue.Table.massThreeWay` at
multiplier one, for the pairs `isospinPairs` of members of a multiplet, the member of lower charge
first. The comparison is defined for all 170 pairs. In 5 of them the member of lower charge is
robustly lighter and in 22 it is robustly heavier. In the others the intervals meet. In 6 of these
the source quotes two different central values. Another 12 consist of a particle and its
antiparticle, which share one stored mass by the definition of `Catalogue.Species.antiparticle`. In
the remaining 125 the source quotes one common value for both charge states, so that it makes no
statement about a splitting.

The statements are about this edition of the tables and are proved by kernel computation.

## Main definitions

* `isospinMultiplets`: the complete isospin multiplets of nonzero isospin, up to charge conjugation.
* `isospinPairs`: the pairs of members of one multiplet, in order of increasing charge.

## Main statements

* `isIsospinMultiplet_of_mem_isospinMultiplets`: each list satisfies the multiplet condition.
* `mem_flatten_isospinMultiplets_iff`: which entries of the catalogue belong to a listed multiplet.
* `isIsospinMultiplet_singleton_of_twoI_eq_zero`: an entry of isospin zero is a multiplet.
* `filter_massThreeWay_eq_robustlyLess_isospinPairs`,
  `filter_massThreeWay_eq_robustlyGreater_isospinPairs`,
  `filter_massThreeWay_eq_undetermined_and_value_ne_isospinPairs`: the resolved mass splittings, of
  either sign, and the unresolved ones between different central values.

## References

* Particle Data Group, F. Takahashi et al., *Review of Particle Physics*, Int. J. Mod. Phys. A
  **41**, 2630011 (2026), [DOI 10.1142/S0217751X26300115](https://doi.org/10.1142/S0217751X26300115),
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The source files are described in
  `EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Table` and
  `EpsilonEridani.Particles.PDG.Edition2026.QuantumNumbers`.
-/

@[expose] public section

namespace EpsilonEridani.Particles.PDG.Edition2026

open Catalogue

/-- The isospin multiplets of nonzero isospin of which the 2026 catalogue contains every charge
state, up to charge conjugation, each as the list of its Monte Carlo numbers in order of increasing
charge. A negative number addresses the antiparticle of a stored entry. A multiplet that is not
closed under charge conjugation is represented by its stored members, the particles. The conjugate
multiplet, with the negated numbers, is omitted (see `Table.IsIsospinMultiplet.neg`); its mass
ordering in charge is the opposite one. -/
def isospinMultiplets : List (List ℤ) :=
  [[1, 2], [-211, 111, 211], [-213, 113, 213], [-10213, 10113, 10213], [-20213, 20113, 20213],
    [-100211, 100111, 100211], [-215, 115, 215], [-10211, 10111, 10211],
    [-100213, 100113, 100213], [-10215, 10115, 10215], [-217, 117, 217], [-30213, 30113, 30213],
    [-219, 119, 219], [311, 321], [313, 323], [10313, 10323], [20313, 20323], [100313, 100323],
    [10311, 10321], [315, 325], [30313, 30323], [10315, 10325], [317, 327], [20315, 20325],
    [319, 329], [421, 411], [423, 413], [10421, 10411], [10423, 10413], [425, 415], [511, 521],
    [513, 523], [515, 525], [2112, 2212], [12112, 12212], [1214, 2124], [22112, 22212],
    [32112, 32212], [2116, 2216], [12116, 12216], [21214, 22124], [42112, 42212], [31214, 32124],
    [1218, 2128], [1114, 2114, 2214, 2224], [31114, 32114, 32214, 32224],
    [1112, 1212, 2122, 2222], [11114, 12114, 12214, 12224], [11112, 11212, 12122, 12222],
    [1116, 1216, 2126, 2226], [21112, 21212, 22122, 22222], [21114, 22114, 22214, 22224],
    [11116, 11216, 12126, 12226], [1118, 2118, 2218, 2228], [3112, 3212, 3222],
    [3114, 3214, 3224], [13112, 13212, 13222], [13114, 13214, 13224], [23112, 23212, 23222],
    [3116, 3216, 3226], [23114, 23214, 23224], [13116, 13216, 13226], [3118, 3218, 3228],
    [3312, 3322], [3314, 3324], [13314, 13324], [4112, 4212, 4222], [4114, 4214, 4224],
    [4132, 4232], [4312, 4322], [4314, 4324], [104314, 104324], [104312, 104322], [5132, 5232]]

/-- The pairs of members of one multiplet of `isospinMultiplets`, the member of lower charge
first. -/
def isospinPairs : List (ℤ × ℤ) :=
  isospinMultiplets.flatMap fun ks =>
    (ks.product ks).filter fun p => ks.idxOf p.1 < ks.idxOf p.2

/-! ### The multiplets -/

/-- The computed facts about the multiplets. They share one kernel computation, because evaluating
the catalogue dominates the cost of each. -/
private theorem isospinMultiplets_checks :
    (∀ ks ∈ isospinMultiplets, catalogue.IsIsospinMultiplet ks.toFinset) ∧
    (∀ p ∈ isospinPairs, ∀ s ∈ catalogue.species p.1, ∀ s' ∈ catalogue.species p.2,
      s.record.charge3 < s'.record.charge3) ∧
    (∀ e ∈ catalogue.entries, (e.1 ∈ isospinMultiplets.flatten ↔
        (∃ i ∈ e.2.record.twoI, i ≠ 0) ∧ e.1 ∉ [5112, 5114, 5222, 5224, 20423]) ∧
      (e.2.record.twoI = some 0 → e.2.record.GellMannNishijima 0)) := by
  decide +kernel

/-- The computed facts about the mass comparisons, in one kernel computation. -/
private theorem isospinPairs_checks :
    (∀ p ∈ isospinPairs, (catalogue.massThreeWay p.1 p.2 1).isSome) ∧
    isospinPairs.filter (fun p => catalogue.massThreeWay p.1 p.2 1 = some .robustlyLess) =
      [(111, 211), (421, 411), (423, 413), (4212, 4222), (4214, 4224)] ∧
    isospinPairs.filter (fun p => catalogue.massThreeWay p.1 p.2 1 = some .robustlyGreater) =
      [(1, 2), (-211, 111), (311, 321), (313, 323), (315, 325), (511, 521), (515, 525),
        (2112, 2212), (3112, 3212), (3112, 3222), (3212, 3222), (3114, 3214), (3114, 3224),
        (3312, 3322), (3314, 3324), (4112, 4212), (4114, 4214), (4132, 4232), (4314, 4324),
        (104314, 104324), (104312, 104322), (5132, 5232)] ∧
    isospinPairs.filter (fun p => catalogue.massThreeWay p.1 p.2 1 = some .undetermined ∧
        ((catalogue.species p.1).bind Species.mass).map Measured.value ≠
          ((catalogue.species p.2).bind Species.mass).map Measured.value) =
      [(-213, 113), (113, 213), (3214, 3224), (4112, 4222), (4114, 4224), (4312, 4322)] := by
  decide +kernel

/-- Every list in `isospinMultiplets` satisfies the quantum-number condition of a complete isospin
multiplet. -/
theorem isIsospinMultiplet_of_mem_isospinMultiplets {ks : List ℤ} (hks : ks ∈ isospinMultiplets) :
    catalogue.IsIsospinMultiplet ks.toFinset :=
  isospinMultiplets_checks.1 ks hks

/-- No Monte Carlo number is listed twice, within a multiplet or in two of them. -/
theorem nodup_flatten_isospinMultiplets : isospinMultiplets.flatten.Nodup := by
  decide +kernel

/-- An entry of the catalogue belongs to a listed multiplet exactly when it has nonzero isospin and
is not one of five entries whose multiplet is incomplete in the source: the `D_1(2430)⁰` (`20423`),
without its charged partner, and the charged `Σ_b` (`5112`, `5222`) and `Σ_b^*` (`5114`, `5224`),
without their neutral partners. -/
theorem mem_flatten_isospinMultiplets_iff {k : ℤ} {x : Species} (hx : x ∈ catalogue.lookup k) :
    k ∈ isospinMultiplets.flatten ↔
      (∃ i ∈ x.record.twoI, i ≠ 0) ∧ k ∉ [5112, 5114, 5222, 5224, 20423] :=
  (isospinMultiplets_checks.2.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)).1

/-- An entry of isospin zero is a complete isospin multiplet by itself. -/
theorem isIsospinMultiplet_singleton_of_twoI_eq_zero {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) (hi : x.record.twoI = some 0) :
    catalogue.IsIsospinMultiplet {k} :=
  Table.isIsospinMultiplet_singleton_iff.mpr ⟨x, Table.mem_species_iff.mpr (.inl hx), hi,
    (isospinMultiplets_checks.2.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)).2 hi⟩

/-! ### The mass splittings -/

/-- Two keys form a pair of `isospinPairs` exactly when they are members of one listed multiplet and
the first precedes the second in it. -/
@[simp]
theorem mem_isospinPairs_iff {k k' : ℤ} : (k, k') ∈ isospinPairs ↔
    ∃ ks ∈ isospinMultiplets, k ∈ ks ∧ k' ∈ ks ∧ ks.idxOf k < ks.idxOf k' := by
  simp only [isospinPairs, List.mem_flatMap, List.mem_filter, List.pair_mem_product,
    decide_eq_true_eq, and_assoc]

/-- Two different members of a multiplet form a pair of `isospinPairs` in one of the two orders. -/
theorem mem_isospinPairs_or_mem_isospinPairs {ks : List ℤ} (hks : ks ∈ isospinMultiplets) {k k' : ℤ}
    (hk : k ∈ ks) (hk' : k' ∈ ks) (hne : k ≠ k') :
    (k, k') ∈ isospinPairs ∨ (k', k) ∈ isospinPairs := by
  have h : ks.idxOf k ≠ ks.idxOf k' := fun h => hne ((List.idxOf_inj hk).mp h)
  simp only [mem_isospinPairs_iff]
  exact h.lt_or_gt.imp (⟨ks, hks, hk, hk', ·⟩) (⟨ks, hks, hk', hk, ·⟩)

/-- The first member of a pair has the lower charge. -/
theorem charge3_lt_charge3_of_mem_isospinPairs {k k' : ℤ} (h : (k, k') ∈ isospinPairs)
    {s s' : Species} (hs : s ∈ catalogue.species k) (hs' : s' ∈ catalogue.species k') :
    s.record.charge3 < s'.record.charge3 :=
  isospinMultiplets_checks.2.1 _ h s hs s' hs'

/-- The catalogue quotes the masses of both members of every pair, so that their comparison is
defined at every multiplier. -/
theorem isSome_massThreeWay_of_mem_isospinPairs {p : ℤ × ℤ} (hp : p ∈ isospinPairs) (n : ℚ≥0) :
    (catalogue.massThreeWay p.1 p.2 n).isSome :=
  Table.isSome_massThreeWay_iff.mpr (Table.isSome_massThreeWay_iff.mp (isospinPairs_checks.1 p hp))

/-- The pairs in which the member of lower charge is lighter for all masses in the intervals at
multiplier one: `π⁰` and `π⁺`, `D⁰` and `D⁺`, `D^*(2007)⁰` and `D^*(2010)⁺`, and the singly and
doubly charged `Σ_c(2455)` and `Σ_c(2520)`. -/
theorem filter_massThreeWay_eq_robustlyLess_isospinPairs :
    isospinPairs.filter (fun p => catalogue.massThreeWay p.1 p.2 1 = some .robustlyLess) =
      [(111, 211), (421, 411), (423, 413), (4212, 4222), (4214, 4224)] :=
  isospinPairs_checks.2.1

/-- The pairs in which the member of lower charge is heavier for all masses in the intervals at
multiplier one. Among them are the down and up quarks, `K⁰` and `K⁺`, `B⁰` and `B⁺`, and the neutron
and the proton. -/
theorem filter_massThreeWay_eq_robustlyGreater_isospinPairs :
    isospinPairs.filter (fun p => catalogue.massThreeWay p.1 p.2 1 = some .robustlyGreater) =
      [(1, 2), (-211, 111), (311, 321), (313, 323), (315, 325), (511, 521), (515, 525),
        (2112, 2212), (3112, 3212), (3112, 3222), (3212, 3222), (3114, 3214), (3114, 3224),
        (3312, 3322), (3314, 3324), (4112, 4212), (4114, 4214), (4132, 4232), (4314, 4324),
        (104314, 104324), (104312, 104322), (5132, 5232)] :=
  isospinPairs_checks.2.2.1

/-- The pairs quoted with different central masses whose intervals at multiplier one meet, so that
the table does not resolve the sign of the splitting: the `ρ(770)`, the neutral and positive
`Σ(1385)`, the neutral and doubly charged `Σ_c(2455)` and `Σ_c(2520)`, and the `Ξ_c'`. -/
theorem filter_massThreeWay_eq_undetermined_and_value_ne_isospinPairs :
    isospinPairs.filter (fun p => catalogue.massThreeWay p.1 p.2 1 = some .undetermined ∧
        ((catalogue.species p.1).bind Species.mass).map Measured.value ≠
          ((catalogue.species p.2).bind Species.mass).map Measured.value) =
      [(-213, 113), (113, 213), (3214, 3224), (4112, 4222), (4114, 4224), (4312, 4322)] :=
  isospinPairs_checks.2.2.2

end EpsilonEridani.Particles.PDG.Edition2026
