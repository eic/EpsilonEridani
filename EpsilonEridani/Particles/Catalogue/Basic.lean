/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Measured.Robust
public import EpsilonEridani.Particles.Catalogue.Species
public import Mathlib.Data.List.AList
import EpsilonEridani.Mathematics.Data.List.AListExtensions

/-!
# Particle catalogues

A catalogue is a finite table of particle species keyed by their Monte Carlo particle numbers.
It is an association list `AList`, so that lookup of a concrete key computes. A particle and its
antiparticle share one entry: the antiparticle is addressed by the negated key, and
`Table.species` returns the stored species at a key that is present, and otherwise the antiparticle
of the species stored at the negated key, unless that species is self-conjugate. A self-conjugate
species (`Species.IsSelfConjugate`), one whose record is a fixed point of
`QuantumRecord.antiparticle`, has no negated key: the numbering scheme assigns no particle to
`-111` or `-22`.

A catalogue is well formed when every species in it is well formed in the sense of
`Species.IsWellFormed` and no key is the negative of a key. The second condition excludes the key
zero, which is its own negative: a species stored there would be its own antiparticle whatever its
record says. Both conditions are decidable, so the well-formedness of a concrete catalogue is
proved by computation.

Charge states are separate entries, and the isospin-multiplet condition is a relation on a set of
keys rather than a merged entry. `Table.IsIsospinMultiplet` is the quantum-number condition that
the members of a complete multiplet satisfy: the species at a set of keys have equal spin, parity,
isospin, baryon, lepton and flavour numbers, and their charges are exactly the `2I + 1` charges
`isospinCharges` admits. Like `QuantumRecord.SameMultipletQuantumNumbers`, it does not tell apart
distinct excitations with the same quantum numbers.

The masses at two keys are compared through `Measured.threeWay`. `Table.massThreeWay` is the
outcome of that comparison when the catalogue quotes both masses. For two members of a multiplet it
says whether the table resolves the sign of their mass splitting.

## Main definitions

* `Table`: an association list from Monte Carlo particle numbers to species.
* `Table.IsWellFormed`: every species is well formed and no key is the negative of a key.
* `Table.species`: lookup of a species, through the negated key for the antiparticle of a species
  that is not self-conjugate.
* `Table.IsIsospinMultiplet`: the entries at a set of keys satisfy the quantum-number
  condition of a complete isospin multiplet.
* `Table.massThreeWay`: the three-way comparison of the masses at two keys.

## Main statements

* `Table.species_neg`: when no key is the negative of a key, as in a well-formed catalogue, the
  species at the negated key is the antiparticle of a species at the key that is not
  self-conjugate; in particular lookup at negated keys preserves mass and width
  (`Table.mass_species_neg`, `Table.width_species_neg`). At the negated key of a self-conjugate
  species there is none (`Table.species_neg_eq_none`); `Table.species_neg_eq_ite` covers both
  cases.
* `Table.IsWellFormed.mono`, `Table.species_mono`, `Table.IsIsospinMultiplet.mono`: a catalogue
  whose entries are among those of a well-formed catalogue is well formed, every species it
  returns is returned by the larger catalogue, and every multiplet in it is a multiplet of the
  larger catalogue, so what is looked up in a small catalogue is unchanged inside a larger one.
* `Table.IsIsospinMultiplet.card_eq`, `Table.IsIsospinMultiplet.eq_of_charge3_eq`: a
  multiplet of doubled isospin `2I` has `2I + 1` members, with distinct charges.
* `Table.isIsospinMultiplet_singleton_iff`: a single key is a multiplet exactly when its species has
  isospin zero and the corresponding charge.
* `Table.IsIsospinMultiplet.neg`: the negated keys of a multiplet without self-conjugate members
  form a multiplet.
* `Table.massThreeWay_swap`, `Table.massThreeWay_neg`, `Table.massThreeWay_mono`: exchanging the
  keys exchanges the two robust outcomes, and the comparison is unchanged at the negated keys of
  species that are not self-conjugate and in a larger catalogue.

## References

* Particle Data Group, *Review of Particle Physics* (2026), reviews "Monte Carlo particle
  numbering scheme" and "Quark model".
-/

public section

namespace EpsilonEridani.Particles.Catalogue

/-- A particle catalogue: a finite map from Monte Carlo particle numbers to species, as an
association list. An antiparticle is not stored; it is addressed by the negated key. -/
abbrev Table := AList fun _ : ℤ => Species

namespace Table

variable (c : Table)

/-! ### Well-formedness -/

/-- A catalogue is well formed when every species in it is well formed and no key is the
negative of a key. In particular the key zero, which is its own negative, does not occur. -/
def IsWellFormed : Prop :=
  (∀ e ∈ c.entries, e.2.IsWellFormed) ∧ ∀ k ∈ c.keys, -k ∉ c.keys

instance : DecidablePred IsWellFormed := fun c =>
  inferInstanceAs (Decidable ((∀ e ∈ c.entries, e.2.IsWellFormed) ∧ ∀ k ∈ c.keys, -k ∉ c.keys))

/-- Well-formedness of a catalogue in terms of lookup and key membership. -/
theorem isWellFormed_iff :
    c.IsWellFormed ↔ (∀ k, ∀ s ∈ c.lookup k, s.IsWellFormed) ∧ ∀ k ∈ c, -k ∉ c := by
  simp only [IsWellFormed, AList.mem_keys]
  refine and_congr ⟨fun h k s hs => h _ (AList.mem_lookup_iff.mp hs), fun h e he => ?_⟩ Iff.rfl
  exact h e.1 e.2 (AList.mem_lookup_iff.mpr he)

variable {c}

/-- Every species stored in a well-formed catalogue is well formed. -/
theorem IsWellFormed.isWellFormed_of_mem_lookup (hc : c.IsWellFormed) {k : ℤ} {s : Species}
    (hs : s ∈ c.lookup k) : s.IsWellFormed :=
  (c.isWellFormed_iff.mp hc).1 k s hs

/-- In a well-formed catalogue, the negative of a key is not a key. -/
theorem IsWellFormed.neg_notMem (hc : c.IsWellFormed) : ∀ k ∈ c, -k ∉ c :=
  (c.isWellFormed_iff.mp hc).2

/-- A well-formed catalogue has no entry at the key zero. -/
theorem IsWellFormed.zero_notMem (hc : c.IsWellFormed) : (0 : ℤ) ∉ c := fun h =>
  hc.neg_notMem 0 h (by rwa [neg_zero])

/-- A catalogue whose entries are among those of a well-formed catalogue is well formed. This
covers every restriction of a catalogue to a set of keys. -/
theorem IsWellFormed.mono {c' : Table} (hc : c.IsWellFormed)
    (h : c'.entries ⊆ c.entries) : c'.IsWellFormed := by
  unfold IsWellFormed at hc ⊢
  exact ⟨fun e he => hc.1 e (h he), fun k hk hk' =>
    hc.2 k (AList.keys_subset_keys_of_entries_subset_entries h hk)
      (AList.keys_subset_keys_of_entries_subset_entries h hk')⟩

/-! ### Lookup with antiparticles -/

variable (c) in
/-- The species at a Monte Carlo particle number: the stored species if the key is present, and
otherwise the antiparticle of the species stored at the negated key, provided that species is not
self-conjugate in the sense of `Species.IsSelfConjugate`. The body is exposed so that lookup in a
concrete catalogue computes. -/
@[expose]
def species (k : ℤ) : Option Species :=
  (c.lookup k).or (((c.lookup (-k)).filter fun s => !decide s.IsSelfConjugate).map
    Species.antiparticle)

/-- At a key that is present, `species` returns the stored species. -/
@[simp]
theorem species_of_mem {k : ℤ} (hk : k ∈ c) : c.species k = c.lookup k :=
  Option.or_of_isSome (AList.lookup_isSome.mpr hk)

/-- At a key that is absent, `species` returns the antiparticle of the species at the negated
key, if there is one and it is not self-conjugate. -/
@[simp]
theorem species_of_notMem {k : ℤ} (hk : k ∉ c) :
    c.species k =
      ((c.lookup (-k)).filter fun s => !decide s.IsSelfConjugate).map Species.antiparticle := by
  simp [species, AList.lookup_eq_none.mpr hk]

/-- A species is returned at a key exactly when it is stored there, or the key is absent and it is
the antiparticle of a species stored at the negated key that is not self-conjugate. -/
theorem mem_species_iff {k : ℤ} {s : Species} :
    s ∈ c.species k ↔ s ∈ c.lookup k ∨ (k ∉ c ∧ ∃ t ∈ c.lookup (-k),
      ¬ t.IsSelfConjugate ∧ t.antiparticle = s) := by
  by_cases hk : k ∈ c
  · simp [hk]
  · simp [hk, AList.lookup_eq_none.mpr hk, and_assoc]

/-- `species` is defined at a key exactly when the key is present, or the species stored at its
negative is not self-conjugate. -/
@[simp]
theorem isSome_species_iff {k : ℤ} : (c.species k).isSome ↔
    k ∈ c ∨ ∃ t ∈ c.lookup (-k), ¬ t.IsSelfConjugate := by
  by_cases hk : k ∈ c
  · simp [AList.lookup_isSome, hk]
  · simp [hk, Option.any_eq_true]

/-- In a catalogue in which no key is the negative of a key, as in a well-formed one
(`Table.IsWellFormed.neg_notMem`), the negated key of a species returns its antiparticle, unless the
species is self-conjugate, in which case it returns nothing. -/
theorem species_neg_eq_ite (hc : ∀ k ∈ c, -k ∉ c) {k : ℤ} {s : Species} (hs : s ∈ c.species k) :
    c.species (-k) = if s.IsSelfConjugate then none
      else some s.antiparticle := by
  by_cases hk : k ∈ c
  · rw [species_of_mem hk] at hs
    rw [species_of_notMem (hc k hk), neg_neg, Option.mem_def.mp hs]
    split_ifs with hsc <;> simp [hsc]
  · obtain ⟨t, ht, htsc, rfl⟩ := ((mem_species_iff.mp hs).resolve_left
      (by simp [AList.lookup_eq_none.mpr hk])).2
    rw [Option.mem_def.mp (mem_species_iff.mpr (Or.inl ht))]
    simp [htsc]

/-- In a catalogue in which no key is the negative of a key, as in a well-formed one, the species
at the negated key is the antiparticle of a species at the key that is not self-conjugate. Applied
twice, it shows that lookup at negated keys is an involution on such species. -/
theorem species_neg (hc : ∀ k ∈ c, -k ∉ c) {k : ℤ} {s : Species} (hs : s ∈ c.species k)
    (hsc : ¬ s.IsSelfConjugate) :
    c.species (-k) = some s.antiparticle := by
  simp [species_neg_eq_ite hc hs, hsc]

/-- In a catalogue in which no key is the negative of a key, there is no species at the negated
key of a self-conjugate species. -/
theorem species_neg_eq_none (hc : ∀ k ∈ c, -k ∉ c) {k : ℤ} {s : Species}
    (hs : s ∈ c.species k) (hsc : s.IsSelfConjugate) :
    c.species (-k) = none := by
  simp [species_neg_eq_ite hc hs, hsc]

/-- In a catalogue in which no key is the negative of a key, lookup at the negated key of a
species that is not self-conjugate returns the same mass. -/
theorem mass_species_neg (hc : ∀ k ∈ c, -k ∉ c) {k : ℤ} {s : Species} (hs : s ∈ c.species k)
    (hsc : ¬ s.IsSelfConjugate) :
    (c.species (-k)).map Species.mass = some s.mass := by
  simp [species_neg hc hs hsc]

/-- In a catalogue in which no key is the negative of a key, lookup at the negated key of a
species that is not self-conjugate returns the same width. -/
theorem width_species_neg (hc : ∀ k ∈ c, -k ∉ c) {k : ℤ} {s : Species} (hs : s ∈ c.species k)
    (hsc : ¬ s.IsSelfConjugate) :
    (c.species (-k)).map Species.width = some s.width := by
  simp [species_neg hc hs hsc]

/-- Every species a well-formed catalogue returns, stored or obtained as an antiparticle, is well
formed. -/
theorem IsWellFormed.isWellFormed_of_mem_species (hc : c.IsWellFormed) {k : ℤ} {s : Species}
    (hs : s ∈ c.species k) : s.IsWellFormed := by
  rcases mem_species_iff.mp hs with hs | ⟨-, t, ht, -, rfl⟩
  · exact hc.isWellFormed_of_mem_lookup hs
  · exact (hc.isWellFormed_of_mem_lookup ht).antiparticle

/-- Lookup is monotone under passing to a catalogue with fewer entries: every species returned by
a catalogue whose entries are among those of a catalogue in which no key is the negative of a key
is returned by the larger catalogue at the same key. -/
theorem species_mono {c' : Table} (hc : ∀ k ∈ c, -k ∉ c) (h : c'.entries ⊆ c.entries)
    {k : ℤ} {s : Species} (hs : s ∈ c'.species k) : s ∈ c.species k := by
  rcases mem_species_iff.mp hs with hs | ⟨-, t, ht, htsc, rfl⟩
  · exact mem_species_iff.mpr (Or.inl (AList.mem_lookup_of_entries_subset_entries h hs))
  · have ht' := AList.mem_lookup_of_entries_subset_entries h ht
    have hk' : k ∉ c := by
      simpa using hc _ (AList.lookup_isSome.mp (Option.isSome_of_mem ht'))
    exact mem_species_iff.mpr (Or.inr ⟨hk', t, ht', htsc, rfl⟩)

end Table

/-! ### Isospin multiplets -/

namespace Table

/-- The species at a finite set of keys satisfy the quantum-number condition of a complete isospin
multiplet. Some member has a doubled isospin `2I`; at every key `Table.species` returns a species
whose record has the same multiplet quantum numbers as that member and whose charge is one of those
`isospinCharges` admits; every admitted charge occurs; and there are `2I + 1` keys. Members are
looked up through `Table.species`, so a multiplet may contain antiparticles, such as the negative
pion in the pion triplet. The condition does not tell apart distinct excitations with the same
quantum numbers: a charge state of one resonance may stand in for the same charge state of an
excitation. -/
def IsIsospinMultiplet (c : Table) (ks : Finset ℤ) : Prop :=
  ∃ k₀ ∈ ks, ∃ s₀ ∈ c.species k₀, ∃ i ∈ s₀.record.twoI,
    (∀ k ∈ ks, ∃ s ∈ c.species k, s.record.SameMultipletQuantumNumbers s₀.record ∧
      s.record.charge3 ∈ isospinCharges i s₀.record.baryonFlavorSum3) ∧
    (∀ q ∈ isospinCharges i s₀.record.baryonFlavorSum3,
      ∃ k ∈ ks, ∃ s ∈ c.species k, s.record.charge3 = q) ∧
    ks.card = i + 1

theorem isIsospinMultiplet_iff (c : Table) (ks : Finset ℤ) : c.IsIsospinMultiplet ks ↔
    ∃ k₀ ∈ ks, ∃ s₀ ∈ c.species k₀, ∃ i ∈ s₀.record.twoI,
      (∀ k ∈ ks, ∃ s ∈ c.species k, s.record.SameMultipletQuantumNumbers s₀.record ∧
        s.record.charge3 ∈ isospinCharges i s₀.record.baryonFlavorSum3) ∧
      (∀ q ∈ isospinCharges i s₀.record.baryonFlavorSum3,
        ∃ k ∈ ks, ∃ s ∈ c.species k, s.record.charge3 = q) ∧
      ks.card = i + 1 := Iff.rfl

instance (c : Table) : DecidablePred c.IsIsospinMultiplet := fun ks =>
  decidable_of_iff _ (isIsospinMultiplet_iff c ks).symm

variable {c : Table} {ks : Finset ℤ}

/-- Every key of a set satisfying the multiplet condition carries a species. -/
theorem IsIsospinMultiplet.isSome_species (h : c.IsIsospinMultiplet ks) {k : ℤ} (hk : k ∈ ks) :
    (c.species k).isSome := by
  obtain ⟨_, -, _, -, _, -, hmem, -, -⟩ := h
  obtain ⟨s, hs, -⟩ := hmem k hk
  exact Option.isSome_of_mem hs

/-- Any two members of a set satisfying the multiplet condition have the same multiplet
quantum numbers. -/
theorem IsIsospinMultiplet.sameMultipletQuantumNumbers (h : c.IsIsospinMultiplet ks) {k k' : ℤ}
    (hk : k ∈ ks) (hk' : k' ∈ ks) {s s' : Species} (hs : s ∈ c.species k)
    (hs' : s' ∈ c.species k') : s.record.SameMultipletQuantumNumbers s'.record := by
  obtain ⟨_, -, _, -, _, -, hmem, -, -⟩ := h
  obtain ⟨t, ht, hsame, -⟩ := hmem k hk
  obtain ⟨t', ht', hsame', -⟩ := hmem k' hk'
  obtain rfl := Option.mem_unique ht hs
  obtain rfl := Option.mem_unique ht' hs'
  exact hsame.trans hsame'.symm

/-- The multiplet condition passes to a larger catalogue: if the entries of `c'` are among those
of a catalogue `c` in which no key is the negative of a key, as in a well-formed one, a set of keys
satisfying the condition in `c'` satisfies it in `c`. -/
theorem IsIsospinMultiplet.mono {c' : Table} (hc : ∀ k ∈ c, -k ∉ c)
    (h : c'.entries ⊆ c.entries) (hm : c'.IsIsospinMultiplet ks) : c.IsIsospinMultiplet ks := by
  obtain ⟨k₀, hk₀, s₀, hs₀, i, hi, hmem, hsurj, hcard⟩ := hm
  refine ⟨k₀, hk₀, s₀, species_mono hc h hs₀, i, hi, fun k hk => ?_, fun q hq => ?_, hcard⟩
  · obtain ⟨s, hs, hrest⟩ := hmem k hk
    exact ⟨s, species_mono hc h hs, hrest⟩
  · obtain ⟨k, hk, s, hs, hq⟩ := hsurj q hq
    exact ⟨k, hk, s, species_mono hc h hs, hq⟩

/-- The antiparticles of a complete isospin multiplet form one: in a catalogue in which no key is
the negative of a key, as in a well-formed one, the negated keys of a multiplet without
self-conjugate members satisfy the multiplet condition. -/
theorem IsIsospinMultiplet.neg (h : c.IsIsospinMultiplet ks) (hc : ∀ k ∈ c, -k ∉ c)
    (hsc : ∀ k ∈ ks, ∀ s ∈ c.species k, ¬ s.IsSelfConjugate) :
    c.IsIsospinMultiplet (ks.image (-·)) := by
  obtain ⟨k₀, hk₀, s₀, hs₀, i, hi, hmem, hsurj, hcard⟩ := h
  have key : ∀ k ∈ ks, ∀ s ∈ c.species k, s.antiparticle ∈ c.species (-k) :=
    fun k hk s hs => species_neg hc hs (hsc k hk s hs)
  refine ⟨-k₀, Finset.mem_image_of_mem _ hk₀, s₀.antiparticle, key k₀ hk₀ s₀ hs₀, i,
    by simpa using hi, fun k' hk' => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨s, hs, hsame, hq⟩ := hmem k hk
    exact ⟨s.antiparticle, key k hk s hs, by simpa using hsame, by simpa using hq⟩
  · obtain ⟨k, hk, s, hs, hq'⟩ := hsurj (-q) (by simpa using hq)
    exact ⟨-k, Finset.mem_image_of_mem _ hk, s.antiparticle, key k hk s hs, by simp [hq']⟩
  · rw [Finset.card_image_of_injective _ neg_injective, hcard]

/-- The multiplet condition holds with any member in place of the witness: every member has the
multiplet quantum numbers of `s` and a charge `isospinCharges` admits, every admitted charge
occurs, and there are `2I + 1` members, with `2I` and the baryon-number and flavour sum read off
`s`. -/
private theorem IsIsospinMultiplet.spec_of_mem (h : c.IsIsospinMultiplet ks) {k : ℤ}
    (hk : k ∈ ks) {s : Species} (hs : s ∈ c.species k) {i : ℕ} (hi : i ∈ s.record.twoI) :
    (∀ k' ∈ ks, ∃ s' ∈ c.species k', s'.record.SameMultipletQuantumNumbers s.record ∧
      s'.record.charge3 ∈ isospinCharges i s.record.baryonFlavorSum3) ∧
    (∀ q ∈ isospinCharges i s.record.baryonFlavorSum3,
      ∃ k' ∈ ks, ∃ s' ∈ c.species k', s'.record.charge3 = q) ∧
    ks.card = i + 1 := by
  obtain ⟨-, -, s₀, -, i₀, hi₀, hmem, hsurj, hcard⟩ := h
  obtain ⟨t, ht, hsame, -⟩ := hmem k hk
  obtain rfl := Option.mem_unique ht hs
  obtain rfl : i = i₀ := Option.mem_unique (hsame.twoI_eq ▸ hi) hi₀
  rw [hsame.baryonFlavorSum3_eq]
  refine ⟨fun k' hk' => ?_, hsurj, hcard⟩
  obtain ⟨s', hs', hsame', hq'⟩ := hmem k' hk'
  exact ⟨s', hs', hsame'.trans hsame.symm, hq'⟩

/-- The charge of every member of a set satisfying the multiplet condition is one of the charges
`isospinCharges` admits, with the doubled isospin and the baryon-number and flavour sum read off
that member. -/
theorem IsIsospinMultiplet.charge3_mem_isospinCharges (h : c.IsIsospinMultiplet ks) {k : ℤ}
    (hk : k ∈ ks) {s : Species} (hs : s ∈ c.species k) {i : ℕ} (hi : i ∈ s.record.twoI) :
    s.record.charge3 ∈ isospinCharges i s.record.baryonFlavorSum3 := by
  obtain ⟨t, ht, -, hq⟩ := (h.spec_of_mem hk hs hi).1 k hk
  rwa [Option.mem_unique ht hs] at hq

/-- Every charge `isospinCharges` admits, with the doubled isospin and the baryon-number and
flavour sum read off any member, occurs in a set satisfying the multiplet condition. -/
theorem IsIsospinMultiplet.exists_charge3_eq (h : c.IsIsospinMultiplet ks) {k : ℤ}
    (hk : k ∈ ks) {s : Species} (hs : s ∈ c.species k) {i : ℕ} (hi : i ∈ s.record.twoI) {q : ℤ}
    (hq : q ∈ isospinCharges i s.record.baryonFlavorSum3) :
    ∃ k' ∈ ks, ∃ s' ∈ c.species k', s'.record.charge3 = q :=
  (h.spec_of_mem hk hs hi).2.1 q hq

/-- A complete isospin multiplet of doubled isospin `2I` has `2I + 1` members, where `2I` may be
read off any member. -/
theorem IsIsospinMultiplet.card_eq (h : c.IsIsospinMultiplet ks) {k : ℤ} (hk : k ∈ ks)
    {s : Species} (hs : s ∈ c.species k) {i : ℕ} (hi : i ∈ s.record.twoI) : ks.card = i + 1 :=
  (h.spec_of_mem hk hs hi).2.2

/-- Distinct members of a complete isospin multiplet have distinct electric charges. -/
theorem IsIsospinMultiplet.eq_of_charge3_eq (h : c.IsIsospinMultiplet ks) {k k' : ℤ}
    (hk : k ∈ ks) (hk' : k' ∈ ks) {s s' : Species} (hs : s ∈ c.species k)
    (hs' : s' ∈ c.species k') (hq : s.record.charge3 = s'.record.charge3) : k = k' := by
  obtain ⟨k₀, hk₀, s₀, hs₀, i, hi, hmem, hsurj, hcard⟩ := h
  -- The charge of a member, read from the catalogue; the default is never used on `ks`.
  let f : ∀ j ∈ ks, ℤ := fun j _ => ((c.species j).map fun t => t.record.charge3).getD 0
  have hf : ∀ {j : ℤ} {t : Species}, t ∈ c.species j → (hj : j ∈ ks) →
      f j hj = t.record.charge3 := fun ht _ => by simp [f, Option.mem_def.mp ht]
  obtain ⟨t₀, -, -, hq₀⟩ := hmem k₀ hk₀
  refine Finset.inj_on_of_surj_on_of_card_le (t := isospinCharges i s₀.record.baryonFlavorSum3)
    f ?_ ?_ ?_ hk hk' ((hf hs hk).trans (hq.trans (hf hs' hk').symm))
  · intro j hj
    obtain ⟨t, ht, -, htq⟩ := hmem j hj
    rwa [hf ht hj]
  · intro q hqT
    obtain ⟨j, hj, t, ht, rfl⟩ := hsurj q hqT
    exact ⟨j, hj, hf ht hj⟩
  · rw [hcard, card_isospinCharges_of_mem hq₀]

/-- A single key is a complete isospin multiplet exactly when its species has isospin zero and its
charge satisfies the Gell-Mann–Nishijima relation at projection zero. -/
theorem isIsospinMultiplet_singleton_iff {k : ℤ} : c.IsIsospinMultiplet {k} ↔
    ∃ s ∈ c.species k, s.record.twoI = some 0 ∧ s.record.GellMannNishijima 0 := by
  constructor
  · intro h
    obtain ⟨k₀, hk₀, s, hs, i, hi, -⟩ := id h
    obtain rfl := Finset.mem_singleton.mp hk₀
    have hcard := h.card_eq hk₀ hs hi
    obtain rfl : i = 0 := by simpa using hcard
    obtain ⟨m, h₁, h₂, -, hm⟩ := (s.record.charge3_mem_isospinCharges_iff 0).mp
      (h.charge3_mem_isospinCharges hk₀ hs hi)
    obtain rfl : m = 0 := by omega
    exact ⟨s, hs, hi, hm⟩
  · rintro ⟨s, hs, hi, hq⟩
    have hmem : s.record.charge3 ∈ isospinCharges 0 s.record.baryonFlavorSum3 :=
      (s.record.charge3_mem_isospinCharges_iff 0).mpr ⟨0, by simp, by simp, by simp, hq⟩
    refine ⟨k, by simp, s, hs, 0, hi, by simpa using ⟨s, hs, .refl _, hmem⟩, fun q hq' => ?_,
      by simp⟩
    have hle := (card_isospinCharges_of_mem hmem).le
    exact ⟨k, by simp, s, hs, Finset.card_le_one.mp hle _ hmem _ hq'⟩

/-! ### Comparing masses -/

variable {k k' : ℤ} {n : ℚ≥0} {o : Measured.ThreeWay}

variable (c k k' n) in
/-- The three-way comparison at multiplier `n` of the masses of the species at two keys. It is
absent when there is no species at one of the keys or its mass is not quoted. The body is exposed so
that comparisons in a concrete catalogue compute. -/
@[expose]
def massThreeWay : Option Measured.ThreeWay :=
  Option.map₂ (fun x y => x.threeWay y n) ((c.species k).bind Species.mass)
    ((c.species k').bind Species.mass)

/-- The outcome of a mass comparison is that of the two quoted masses. -/
theorem massThreeWay_eq_some_iff : c.massThreeWay k k' n = some o ↔
    ∃ x ∈ (c.species k).bind Species.mass, ∃ y ∈ (c.species k').bind Species.mass,
      x.threeWay y n = o := by
  simp only [massThreeWay, Option.map₂_eq_some_iff, exists_and_left]

/-- Two masses are compared exactly when both are quoted. -/
@[simp]
theorem isSome_massThreeWay_iff : (c.massThreeWay k k' n).isSome ↔
    ((c.species k).bind Species.mass).isSome ∧ ((c.species k').bind Species.mass).isSome := by
  simp [Option.isSome_iff_exists, massThreeWay_eq_some_iff]

variable (c k k' n) in
/-- Exchanging the two keys exchanges the two robust outcomes. -/
theorem massThreeWay_swap :
    c.massThreeWay k' k n = (c.massThreeWay k k' n).map Measured.ThreeWay.swap := by
  rw [massThreeWay, massThreeWay, Option.map_map₂, Option.map₂_swap]
  simp only [← Measured.threeWay_swap]

/-- In a catalogue in which no key is the negative of a key, as in a well-formed one, the masses at
the negated keys of two species that are not self-conjugate compare as those of the species. -/
theorem massThreeWay_neg (hc : ∀ k ∈ c, -k ∉ c) {s s' : Species} (hs : s ∈ c.species k)
    (hs' : s' ∈ c.species k') (hsc : ¬ s.IsSelfConjugate) (hsc' : ¬ s'.IsSelfConjugate) :
    c.massThreeWay (-k) (-k') n = c.massThreeWay k k' n := by
  simp [massThreeWay, species_neg hc hs hsc, species_neg hc hs' hsc', Option.mem_def.mp hs,
    Option.mem_def.mp hs']

/-- A mass comparison made in a catalogue holds in every larger one in which no key is the negative
of a key, as in a well-formed one. -/
theorem massThreeWay_mono {c' : Table} (hc : ∀ k ∈ c, -k ∉ c) (h : c'.entries ⊆ c.entries)
    (ho : o ∈ c'.massThreeWay k k' n) : o ∈ c.massThreeWay k k' n := by
  simp only [Option.mem_def, massThreeWay_eq_some_iff, Option.bind_eq_some_iff] at ho ⊢
  obtain ⟨x, ⟨s, hs, hx⟩, y, ⟨t, ht, hy⟩, hxy⟩ := ho
  exact ⟨x, ⟨s, species_mono hc h hs, hx⟩, y, ⟨t, species_mono hc h ht, hy⟩, hxy⟩

end Table

/-! ### Examples -/

-- A table with the charged and neutral pions and the proton, with illustrative masses in GeV
-- close to the tabulated ones. It is well formed; the negative pion is returned at the key
-- `-211` with negative charge and the charged-pion mass; the pion triplet `{211, 111, -211}` has
-- two distinct central masses and is a complete isospin multiplet, while the pair `{211, 111}`
-- is not. The self-conjugate neutral pion has no negated key, so nothing is returned at `-111` and
-- `{211, -111, -211}` is not a multiplet. The neutral pion lies robustly below the charged one,
-- while the two charged pions share one mass and are not ordered.
example :
    let piPlus : Species :=
      { record :=
          { charge3 := 3, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
            bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := none,
            gParity := some (-1), twoI := some 2 }
        mass := some ⟨13957039 / 10 ^ 8, 18 / 10 ^ 8, 18 / 10 ^ 8⟩
        width := none, name := "pi+", provenance := "S008" }
    let piZero : Species :=
      { record :=
          { charge3 := 0, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
            bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := some 1,
            gParity := some (-1), twoI := some 2 }
        mass := some ⟨1349768 / 10 ^ 7, 5 / 10 ^ 7, 5 / 10 ^ 7⟩
        width := none, name := "pi0", provenance := "S009" }
    let proton : Species :=
      { record :=
          { charge3 := 3, baryon3 := 3, lepton := 0, strangeness := 0, charm := 0,
            bottomness := 0, topness := 0, twoJ := 1, parity := some 1, cParity := none,
            gParity := none, twoI := some 1 }
        mass := some ⟨93827208816 / 10 ^ 11, 29 / 10 ^ 11, 29 / 10 ^ 11⟩
        width := none, name := "p", provenance := "S016" }
    let c : Table := [⟨211, piPlus⟩, ⟨111, piZero⟩, ⟨2212, proton⟩].toAList
    c.IsWellFormed ∧
      (c.species (-211)).map (·.record.charge3) = some (-3) ∧
      ((c.species (-211)).bind Species.mass).map Measured.value = some (13957039 / 10 ^ 8) ∧
      ((c.species 211).bind Species.mass).map Measured.value ≠
        ((c.species 111).bind Species.mass).map Measured.value ∧
      c.IsIsospinMultiplet {211, 111, -211} ∧ ¬ c.IsIsospinMultiplet {211, 111} ∧
      c.species (-111) = none ∧ ¬ c.IsIsospinMultiplet {211, -111, -211} ∧
      c.massThreeWay 111 211 1 = some .robustlyLess ∧
      c.massThreeWay (-211) 211 1 = some .undetermined := by
  decide +kernel

-- Storing a species at the key zero, or at both a key and its negative, makes a table ill
-- formed, even when every species in it is well formed.
example :
    let piZero : Species :=
      { record :=
          { charge3 := 0, baryon3 := 0, lepton := 0, strangeness := 0, charm := 0,
            bottomness := 0, topness := 0, twoJ := 0, parity := some (-1), cParity := some 1,
            gParity := some (-1), twoI := some 2 }
        mass := none, width := none, name := "pi0", provenance := "S009" }
    piZero.IsWellFormed ∧
      ¬ Table.IsWellFormed [⟨0, piZero⟩].toAList ∧
      ¬ Table.IsWellFormed [⟨111, piZero⟩, ⟨-111, piZero⟩].toAList := by
  decide +kernel

end EpsilonEridani.Particles.Catalogue
