/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Basic
public import EpsilonEridani.Particles.PDG.ChargeState
public import EpsilonEridani.Particles.PDG.MassWidth
public import EpsilonEridani.Particles.PDG.QuantumNumbers

/-!
# Catalogue entries from the published tables

A row of the mass-and-width file has a mass, a width and a name, shared by the charge states it
lists. The other quantum numbers of a charge state come from a second table, keyed by Monte Carlo
number, and from the number itself. This file joins the three sources into the
`Catalogue.Species` that a catalogue stores under the Monte Carlo number.

* The mass and the width are those of the row, with their printed decimals read as rationals.
* The electric charge is the one the row prints at the position of the Monte Carlo number.
* Baryon number, lepton number, strangeness, charm, bottomness and topness are the values
  of the flavour assignment `Catalogue.MonteCarloNumber.flavor` at the number.
* Spin, parity, C-parity, G-parity and isospin come from the quantum-number table. Its row for a
  charged meson can report the C-parity of the neutral member of the multiplet, so the C-parity of
  a charged state is left absent.

A quantum number that the source leaves blank, marks with a question mark, or reports as two
alternatives is absent from the record. The spin is the one field a `Catalogue.QuantumRecord`
cannot leave absent. A state whose spin is not reported as a single value therefore has no record,
and like a Monte Carlo number without a flavour assignment it is given no entry.

## Main definitions

* `MassWidth.Quantity.toMeasured`: the measured quantity a printed value and its errors denote.
* `MassWidth.ChargeState.record?`, `MassWidth.ChargeState.species?`: the quantum-number record and
  the species of a charge state.
* `MassWidth.Row.catalogueEntries?`, `MassWidth.fileCatalogueEntries?`: the keyed species of a row
  and of a list of rows.
* `MassWidth.fileCatalogue`: the catalogue of a list of rows with distinct Monte Carlo numbers.

## Main statements

* `MassWidth.ChargeState.isSome_record?_iff`: a charge state has a record exactly when the
  quantum-number table reports a single spin.
* `MassWidth.mem_lookup_fileCatalogue_iff`, `MassWidth.mem_fileCatalogue_iff`: the species stored
  in the catalogue of a list of rows, and the Monte Carlo numbers under which there is one.
* `MassWidth.Row.nodup_map_charge3_of_catalogueEntries?`: the entries of a row with distinct
  printed charges have distinct charges.
* `MassWidth.nodupKeys_of_fileCatalogueEntries?`: if the Monte Carlo numbers of a list of rows are
  distinct, so are the keys of its entries.

## References

* Particle Data Group, *Review of Particle Physics* (2026), header of
  [mass_width_2026.txt](https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt).
* Particle Data Group, [PDG API database schema](https://pdgapi.lbl.gov/doc/schema.html),
  table `pdgparticle`.
-/

public section

namespace EpsilonEridani.Particles.PDG.MassWidth

open Catalogue

-- The join is exposed so that the entries of concrete tables compute in importing modules.
@[expose] section

/-- The measured quantity denoted by a printed value with its two errors. -/
def Quantity.toMeasured (q : Quantity) : Measured where
  value := q.value.toRat
  errPlus := ⟨q.errPlus.toRat, Decimal.toRat_nonneg_iff.mpr q.errPlus_nonneg⟩
  errMinus := ⟨q.errMinus.toRat, Decimal.toRat_nonneg_iff.mpr q.errMinus_nonneg⟩

/-- The quantum-number record of a charge state, given the fields the quantum-number table lists
for it. The charge is the printed one, and the other additive numbers are those of the flavour
assignment. There is no record when the table does not report a single spin. The C-parity of a
charged state is absent, whatever the table reports. -/
def ChargeState.record? (s : ChargeState) (f : QuantumNumbers.Fields) : Option QuantumRecord :=
  ((f.spin.bind (·.value?)).bind (·.twoJ?)).map fun twoJ =>
    { s.flavor with
      charge3 := s.charge3
      twoJ := twoJ
      parity := f.parity.bind (·.value?)
      cParity := if s.charge3 = 0 then f.cColumn.bind (·.value?) else none
      gParity := f.gParity.bind (·.value?)
      twoI := f.isospin.bind (·.twoI?) }

/-- The species of a charge state on the row `r`, given its entry `e` in the quantum-number table.
It has the mass, the width and the name of the row, and the provenance identifier of `e`. -/
def ChargeState.species? (s : ChargeState) (r : Row) (e : QuantumNumbers.Entry) : Option Species :=
  (s.record? e.fields).map fun q =>
    { record := q
      mass := r.mass.map Quantity.toMeasured
      width := r.width.map (.inl ·.toMeasured)
      name := String.ofList r.name
      provenance := e.pdgid }

/-- The catalogue entries of a row, given the quantum-number table `t`: the species of each of its
charge states, under the Monte Carlo number. A charge state is omitted when `t` has no entry for
it or reports no single spin. The result is `none` when the row does not list as many charges as
Monte Carlo numbers. -/
def Row.catalogueEntries? (t : AList fun _ : ℤ => QuantumNumbers.Entry) (r : Row) :
    Option (List (Σ _ : ℤ, Species)) :=
  (chargeStates r.ids r.charges).map (List.filterMap fun s =>
    ((t.lookup s.id).bind (s.species? r)).map (Sigma.mk s.id))

/-- The catalogue entries of a list of rows, in the order of the rows. The result is `none` when
some row does not list as many charges as Monte Carlo numbers. -/
def fileCatalogueEntries? (t : AList fun _ : ℤ => QuantumNumbers.Entry) (rows : List Row) :
    Option (List (Σ _ : ℤ, Species)) :=
  (rows.mapM (Row.catalogueEntries? t)).map List.flatten

end

/-! ### The fields of an entry -/

@[simp] theorem Quantity.value_toMeasured (q : Quantity) :
    q.toMeasured.value = q.value.toRat := (rfl)

@[simp] theorem Quantity.coe_errPlus_toMeasured (q : Quantity) :
    (q.toMeasured.errPlus : ℚ) = q.errPlus.toRat := (rfl)

@[simp] theorem Quantity.coe_errMinus_toMeasured (q : Quantity) :
    (q.toMeasured.errMinus : ℚ) = q.errMinus.toRat := (rfl)

/-- The record of a charge state, field by field. -/
theorem ChargeState.record?_eq_some_iff {s : ChargeState} {f : QuantumNumbers.Fields}
    {q : QuantumRecord} : s.record? f = some q ↔
      f.spin = some (.value (.exact q.twoJ)) ∧
      q.toAdditiveQuantumNumbers = { s.flavor with charge3 := s.charge3 } ∧
      q.parity = f.parity.bind (·.value?) ∧
      q.cParity = (if s.charge3 = 0 then f.cColumn.bind (·.value?) else none) ∧
      q.gParity = f.gParity.bind (·.value?) ∧ q.twoI = f.isospin.bind (·.twoI?) := by
  simp only [record?, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    QuantumNumbers.Reported.value?_eq_some_iff, QuantumNumbers.Spin.twoJ?_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, hf, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hf, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hf, ha, hp, hc, hg, hi⟩
    exact ⟨_, ⟨_, ⟨_, hf, rfl⟩, rfl⟩, by simp [QuantumRecord.ext_iff, ha, hp, hc, hg, hi]⟩

/-- A charge state has a record exactly when the quantum-number table reports a single spin. -/
@[simp]
theorem ChargeState.isSome_record?_iff {s : ChargeState} {f : QuantumNumbers.Fields} :
    (s.record? f).isSome ↔ ∃ j, f.spin = some (.value (.exact j)) := by
  simp [record?, Option.isSome_iff_exists, Option.bind_eq_some_iff]

/-- The species of a charge state, field by field. -/
theorem ChargeState.species?_eq_some_iff {s : ChargeState} {r : Row} {e : QuantumNumbers.Entry}
    {x : Species} : s.species? r e = some x ↔
      s.record? e.fields = some x.record ∧ x.mass = r.mass.map Quantity.toMeasured ∧
      x.width = r.width.map (.inl ·.toMeasured) ∧ x.name = String.ofList r.name ∧
      x.provenance = e.pdgid := by
  simp only [species?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hq, hm, hw, hn, hp⟩
    exact ⟨_, hq, by simp [Species.ext_iff, hm, hw, hn, hp]⟩

/-- A charge state has a species exactly when the quantum-number table reports a single spin. -/
@[simp]
theorem ChargeState.isSome_species?_iff {s : ChargeState} {r : Row} {e : QuantumNumbers.Entry} :
    (s.species? r e).isSome ↔ ∃ j, e.fields.spin = some (.value (.exact j)) := by
  simp [species?]

/-- The charge of the species of a charge state is the charge its row prints. -/
theorem ChargeState.charge3_of_species? {s : ChargeState} {r : Row} {e : QuantumNumbers.Entry}
    {x : Species} (h : s.species? r e = some x) : x.record.charge3 = s.charge3 := by
  rw [(record?_eq_some_iff.mp (species?_eq_some_iff.mp h).1).2.1]

/-! ### The entries of a row -/

variable {t : AList fun _ : ℤ => QuantumNumbers.Entry}

/-- A row has a list of entries exactly when it lists as many charges as Monte Carlo numbers. -/
@[simp]
theorem Row.isSome_catalogueEntries?_iff {r : Row} :
    (r.catalogueEntries? t).isSome ↔ r.ids.length = r.charges.length := by
  simp [catalogueEntries?]

/-- The entries of a row are the species of the charge states that it lists, those for which the
quantum-number table determines one. -/
theorem Row.mem_iff_of_catalogueEntries? {r : Row} {es : List (Σ _ : ℤ, Species)}
    (h : r.catalogueEntries? t = some es) {k : ℤ} {x : Species} :
    ⟨k, x⟩ ∈ es ↔ ∃ s : ChargeState, s.id = k ∧
      (∃ i : ℕ, r.ids[i]? = some s.id ∧ r.charges[i]? = some s.charge3) ∧
      ∃ e ∈ t.lookup k, s.species? r e = some x := by
  obtain ⟨states, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.mem_filterMap, mem_iff_exists_getElem?_of_chargeStates hs,
    Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.mem_def]
  constructor
  · rintro ⟨s, hi, y, ⟨e, he, hy⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ : s.id = k ∧ y = x := by simpa using hxy
    exact ⟨s, rfl, hi, e, he, hy⟩
  · rintro ⟨s, rfl, hi, e, he, hy⟩
    exact ⟨s, hi, x, ⟨e, he, hy⟩, rfl⟩

/-- The keys of the entries of a row, paired with their charges, form a sublist of its Monte Carlo
numbers paired with its printed charges. -/
theorem Row.map_key_charge3_sublist_of_catalogueEntries? {r : Row}
    {es : List (Σ _ : ℤ, Species)} (h : r.catalogueEntries? t = some es) :
    (es.map fun e => (e.1, e.2.record.charge3)).Sublist (r.ids.zip r.charges) := by
  obtain ⟨states, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine List.Sublist.trans ?_ (map_id_charge3_sublist_of_chargeStates hs)
  clear h hs
  induction states with
  | nil => simp
  | cons s states ih =>
    rw [List.filterMap_cons, List.map_cons]
    split
    · exact ih.cons _
    · next e he =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨_, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      rw [List.map_cons, ChargeState.charge3_of_species? hx]
      exact ih.cons_cons _

/-- The keys of the entries of a row form a sublist of its Monte Carlo numbers. -/
theorem Row.keys_sublist_of_catalogueEntries? {r : Row} {es : List (Σ _ : ℤ, Species)}
    (h : r.catalogueEntries? t = some es) : es.keys.Sublist r.ids := by
  simpa only [List.map_map, Function.comp_def, List.keys,
    List.map_fst_zip (isSome_catalogueEntries?_iff.mp (Option.isSome_of_eq_some h)).le]
    using (map_key_charge3_sublist_of_catalogueEntries? h).map Prod.fst

/-- The entries of a row that prints no charge twice have distinct charges. -/
theorem Row.nodup_map_charge3_of_catalogueEntries? {r : Row} {es : List (Σ _ : ℤ, Species)}
    (h : r.catalogueEntries? t = some es) (hq : r.charges.Nodup) :
    (es.map (·.2.record.charge3)).Nodup := by
  refine List.Sublist.nodup ?_ hq
  simpa only [List.map_map, Function.comp_def,
    List.map_snd_zip (isSome_catalogueEntries?_iff.mp (Option.isSome_of_eq_some h)).ge]
    using (map_key_charge3_sublist_of_catalogueEntries? h).map Prod.snd

/-! ### The entries of a list of rows -/

/-- A list of rows has a list of entries exactly when every row lists as many charges as Monte
Carlo numbers. -/
@[simp]
theorem isSome_fileCatalogueEntries?_iff {rows : List Row} :
    (fileCatalogueEntries? t rows).isSome ↔ ∀ r ∈ rows, r.ids.length = r.charges.length := by
  simp [fileCatalogueEntries?]

/-- The entries of a list of rows are the species of the charge states that its rows list, those
for which the quantum-number table determines one. -/
theorem mem_iff_of_fileCatalogueEntries? {rows : List Row} {es : List (Σ _ : ℤ, Species)}
    (h : fileCatalogueEntries? t rows = some es) {k : ℤ} {x : Species} :
    ⟨k, x⟩ ∈ es ↔ ∃ r ∈ rows, ∃ s : ChargeState, s.id = k ∧
      (∃ i : ℕ, r.ids[i]? = some s.id ∧ r.charges[i]? = some s.charge3) ∧
      ∃ e ∈ t.lookup k, s.species? r e = some x := by
  obtain ⟨ess, hess, rfl⟩ := Option.map_eq_some_iff.mp h
  have hrows := List.mapM_eq_some_iff_forall₂.mp hess
  clear h hess
  induction hrows with
  | nil => simp
  | cons hr _ ih =>
    simp only [List.flatten_cons, List.mem_append, ih, Row.mem_iff_of_catalogueEntries? hr,
      List.mem_cons, exists_eq_or_imp]

/-- If the Monte Carlo numbers of a list of rows are pairwise distinct, across rows as well as
within a row, then so are the keys of its entries. -/
theorem nodupKeys_of_fileCatalogueEntries? {rows : List Row} {es : List (Σ _ : ℤ, Species)}
    (h : fileCatalogueEntries? t rows = some es) (hkeys : (rows.flatMap Row.ids).Nodup) :
    es.NodupKeys := by
  obtain ⟨ess, hess, rfl⟩ := Option.map_eq_some_iff.mp h
  suffices hs : ess.flatten.keys.Sublist (rows.flatMap Row.ids) from hs.nodup hkeys
  have hrows := List.mapM_eq_some_iff_forall₂.mp hess
  clear h hess hkeys
  induction hrows with
  | nil => simp
  | cons hr _ ih =>
    simpa [List.keys] using (Row.keys_sublist_of_catalogueEntries? hr).append ih

/-! ### The catalogue of a file -/

/-- The catalogue of a list of rows, given the quantum-number table `t`. It is defined when every
row lists as many charges as Monte Carlo numbers and the Monte Carlo numbers are pairwise
distinct. Both conditions are decidable. -/
@[expose]
def fileCatalogue (t : AList fun _ : ℤ => QuantumNumbers.Entry) (rows : List Row)
    (hlen : ∀ r ∈ rows, r.ids.length = r.charges.length)
    (hkeys : (rows.flatMap Row.ids).Nodup) : Table where
  entries := (fileCatalogueEntries? t rows).get (isSome_fileCatalogueEntries?_iff.mpr hlen)
  nodupKeys := nodupKeys_of_fileCatalogueEntries? (Option.some_get _).symm hkeys

variable {rows : List Row} {hlen : ∀ r ∈ rows, r.ids.length = r.charges.length}
  {hkeys : (rows.flatMap Row.ids).Nodup}

/-- The entries of the catalogue of a list of rows are the entries of the rows, in order. -/
theorem fileCatalogueEntries?_eq_some_entries :
    fileCatalogueEntries? t rows = some (fileCatalogue t rows hlen hkeys).entries :=
  (Option.some_get _).symm

/-- The species stored at a Monte Carlo number `k` is that of the charge state that a row lists
under `k`, with the quantum numbers `t` lists for `k`. -/
theorem mem_lookup_fileCatalogue_iff {k : ℤ} {x : Species} :
    x ∈ (fileCatalogue t rows hlen hkeys).lookup k ↔ ∃ r ∈ rows, ∃ s : ChargeState, s.id = k ∧
      (∃ i : ℕ, r.ids[i]? = some s.id ∧ r.charges[i]? = some s.charge3) ∧
      ∃ e ∈ t.lookup k, s.species? r e = some x :=
  AList.mem_lookup_iff.trans
    (mem_iff_of_fileCatalogueEntries? fileCatalogueEntries?_eq_some_entries)

/-- A Monte Carlo number has an entry exactly when some row lists it, the flavour assignment is
defined on it, and `t` reports a single spin for it. -/
theorem mem_fileCatalogue_iff {k : ℤ} :
    k ∈ fileCatalogue t rows hlen hkeys ↔ (∃ r ∈ rows, k ∈ r.ids) ∧
      (MonteCarloNumber.flavor k).isSome ∧
      ∃ e ∈ t.lookup k, ∃ j, e.fields.spin = some (.value (.exact j)) := by
  rw [← AList.lookup_isSome, Option.isSome_iff_exists]
  simp only [← Option.mem_def (a := (_ : Species)), mem_lookup_fileCatalogue_iff]
  constructor
  · rintro ⟨x, r, hr, s, rfl, ⟨i, hi, -⟩, e, he, hx⟩
    exact ⟨⟨r, hr, List.mem_of_getElem? hi⟩, s.flavor_isSome, e, he, _,
      (ChargeState.record?_eq_some_iff.mp (ChargeState.species?_eq_some_iff.mp hx).1).1⟩
  · rintro ⟨⟨r, hr, hkr⟩, hk, e, he, hj⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hkr
    obtain ⟨q, hq⟩ : ∃ q, r.charges[i]? = some q := by
      simpa [List.getElem?_eq_some_iff, ← hlen r hr] using (List.getElem?_eq_some_iff.mp hi).1
    let s : ChargeState := ⟨k, q, hk⟩
    obtain ⟨x, hx⟩ : ∃ x, s.species? r e = some x :=
      Option.isSome_iff_exists.mp (ChargeState.isSome_species?_iff.mpr hj)
    exact ⟨x, r, hr, s, rfl, ⟨i, hi, hq⟩, e, he, hx⟩

end EpsilonEridani.Particles.PDG.MassWidth
