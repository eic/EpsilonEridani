/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.JPC
public import EpsilonEridani.Particles.PDG.CatalogueEntry
public import EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Table

/-!
# The pinned 2026 particle catalogue

`catalogue` is the particle catalogue of the 2026 *Review of Particle Physics*. It joins
the mass-and-width table `massWidthRows`, the quantum-number table `quantumNumberEntries` and the
flavour assignment `Catalogue.MonteCarloNumber.flavor`, through
`MassWidth.fileCatalogue`. An entry is keyed by its Monte Carlo number. Its mass and width,
in GeV, and its charge come from the mass-and-width file; its spin, parity, C-parity, G-parity and
isospin come from the quantum-number table; and its remaining additive quantum numbers come from
the Monte Carlo number.

Of the 322 Monte Carlo numbers of the file, 279 have an entry. The others are those whose record
could not be completed without inventing a value:

* 36 numbers on which the flavour assignment is undefined
  (`filter_isNone_flavor_flatMap_ids_massWidthRows`):
  the mass eigenstates `130` and `310` of the neutral kaon, and mesons whose code has a leading
  digit `9` because they are not assigned within the quark model;
* 7 charge states of excited `Ξ` and `Ω` baryons, for which the quantum-number table prints a
  question mark or a lower bound as the spin
  (`filter_isSome_flavor_notMem_catalogue_flatMap_ids_massWidthRows`).

The remaining statements compare the entries with what is expected of them. The spin that the
Monte Carlo number encodes is the listed one except for five charmed-baryon entries, and it is not
defined for the elementary particles. No entry has a `J^{PC}` that a quark-antiquark pair cannot
attain. Every tabulated width is a nonnegative measured value, and the tabulated value is zero for
the gluon, the photon, the electron and the proton only.

The statements below are about this edition of the tables. They are proved by kernel computation.
The isospin multiplets of the catalogue are in
`EpsilonEridani.Particles.PDG.Edition2026.IsospinMultiplets`.

## Main definitions

* `catalogue`: the pinned catalogue.

## Main statements

* `mem_lookup_catalogue_iff`: the entries of the catalogue in terms of the source tables.
* `mem_catalogue_iff`: the Monte Carlo numbers that have an entry.
* `isWellFormed_catalogue`: the catalogue is well formed.
* `flavor_eq_some_of_mem_lookup_catalogue`: the additive quantum numbers of every entry, including
  the charge printed in the mass-and-width file, are those derived from its Monte Carlo number.
* `quantumNumbers?_bind_charge3_of_mem_lookup_catalogue`: that charge is also the one listed in the
  quantum-number table.
* `twoJ_eq_some_iff_of_mem_lookup_catalogue`: the entries whose listed spin is the one encoded in
  the Monte Carlo number.
* `not_hasUnattainableJPC_of_mem_lookup_catalogue`: no entry has a `J^{PC}` that is not attainable
  by a quark-antiquark pair.
* `lower_one_nonneg_of_inl_mem_width_catalogue`: the tabulated widths are nonnegative.
* `exists_inl_mem_width_value_eq_zero_iff_of_mem_lookup_catalogue`: the entries with a tabulated
  width of zero.

## References

* Particle Data Group, F. Takahashi et al., *Review of Particle Physics*, Int. J. Mod. Phys. A
  **41**, 2630011 (2026), [DOI 10.1142/S0217751X26300115](https://doi.org/10.1142/S0217751X26300115),
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The source files are described in
  `EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Table` and
  `EpsilonEridani.Particles.PDG.Edition2026.QuantumNumbers`.
-/

@[expose] public section

namespace EpsilonEridani.Particles.PDG.Edition2026

open Catalogue MassWidth

/-- The particle catalogue of the 2026 *Review of Particle Physics*: the join of the
mass-and-width table, the quantum-number table and the flavour assignment of the Monte Carlo
numbering scheme. -/
def catalogue : Table :=
  fileCatalogue quantumNumberEntries massWidthRows
    (fun _ => length_ids_eq_length_charges_of_mem_massWidthRows) nodup_flatMap_ids_massWidthRows

/-- The computed facts about the entries. They share one kernel computation, because evaluating
the join dominates the cost of each. -/
private theorem catalogue_checks :
    catalogue.entries.length = 279 ∧ ∀ e ∈ catalogue.entries, 0 < e.1 ∧ e.2.IsWellFormed ∧
      MonteCarloNumber.flavor e.1 = some e.2.record.toAdditiveQuantumNumbers ∧
      (quantumNumbers? e.1).bind (·.charge3) = some e.2.record.charge3 ∧
      (MonteCarloNumber.twoJ e.1 = none ↔ e.1 ≤ 25) ∧
      (∀ j ∈ MonteCarloNumber.twoJ e.1,
        j ≠ e.2.record.twoJ ↔ e.1 ∈ [104122, 104312, 104314, 104322, 104324]) ∧
      ¬ e.2.record.HasUnattainableJPC ∧
      ((e.2.width.bind Sum.getLeft?).map Measured.value = some 0 ↔ e.1 ∈ [11, 21, 22, 2212]) ∧
      ∀ y ∈ e.2.width, y.isLeft ∧ ∀ w ∈ y.getLeft?, 0 ≤ w.lower 1 := by
  decide +kernel

/-- The catalogue has 279 entries. -/
@[simp]
theorem length_entries_catalogue : catalogue.entries.length = 279 :=
  catalogue_checks.1

/-- Every entry of the catalogue is keyed by a positive Monte Carlo number, that of the particle
and not of the antiparticle. -/
theorem pos_of_mem_catalogue {k : ℤ} (hk : k ∈ catalogue) : 0 < k := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (AList.lookup_isSome.mpr hk)
  exact (catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)).1

/-- The species stored at a Monte Carlo number `k` is that of the charge state that a row of the
mass-and-width table lists under `k`, with the quantum numbers listed for `k`. -/
theorem mem_lookup_catalogue_iff {k : ℤ} {x : Species} :
    x ∈ catalogue.lookup k ↔ ∃ r ∈ massWidthRows, ∃ s : ChargeState, s.id = k ∧
      (∃ i : ℕ, r.ids[i]? = some s.id ∧ r.charges[i]? = some s.charge3) ∧
      ∃ e ∈ quantumNumberEntries.lookup k, s.species? r e = some x :=
  mem_lookup_fileCatalogue_iff

/-- A Monte Carlo number has an entry in the catalogue exactly when the flavour assignment is
defined on it and the quantum-number table reports a single spin for it. -/
theorem mem_catalogue_iff {k : ℤ} :
    k ∈ catalogue ↔ (MonteCarloNumber.flavor k).isSome ∧
      ∃ f ∈ quantumNumbers? k, ∃ j, f.spin = some (.value (.exact j)) := by
  simp only [catalogue, mem_fileCatalogue_iff, ← mem_quantumNumberEntries_iff, quantumNumbers?,
    Option.mem_map, exists_exists_and_eq_and, and_iff_right_iff_imp]
  rintro ⟨-, e, he, -⟩
  exact AList.lookup_isSome.mp (Option.isSome_of_mem he)

/-- The catalogue is well formed. -/
theorem isWellFormed_catalogue : catalogue.IsWellFormed := by
  refine catalogue.isWellFormed_iff.mpr ⟨fun k x hx => ?_, fun k hk hk' => ?_⟩
  · exact (catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)).2.1
  · have := pos_of_mem_catalogue hk
    have := pos_of_mem_catalogue hk'
    omega

/-- The Monte Carlo numbers of the mass-and-width file on which the flavour assignment is
undefined. They have no entry in the catalogue. -/
theorem filter_isNone_flavor_flatMap_ids_massWidthRows :
    (massWidthRows.flatMap Row.ids).filter (fun k => (MonteCarloNumber.flavor k).isNone) =
      [9000221, 9010221, 9000111, 9000211, 9020221, 9030221, 9010225, 9010113, 9010213, 9020113,
        9020213, 9000115, 9000215, 9010111, 9010211, 9050225, 9060225, 9050221, 9070225, 9080225,
        9090225, 310, 130, 9000311, 9000321, 9000313, 9000323, 9020311, 9020321, 9010315, 9010325,
        9000443, 9010443, 9020443, 9000553, 9010553] := by
  decide +kernel

/-- The Monte Carlo numbers of the mass-and-width file on which the flavour assignment is defined
but which have no entry in the catalogue, because the quantum-number table reports no single
spin for them. -/
theorem filter_isSome_flavor_notMem_catalogue_flatMap_ids_massWidthRows :
    (massWidthRows.flatMap Row.ids).filter
      (fun k => (MonteCarloNumber.flavor k).isSome ∧ k ∉ catalogue) =
      [203312, 203322, 103316, 103326, 203316, 203326, 203338] := by
  decide +kernel

/-- The additive quantum numbers of an entry are those that the flavour assignment derives from
its Monte Carlo number. For the charge, which the entry takes from the mass-and-width file, this
is an agreement between two sources. -/
theorem flavor_eq_some_of_mem_lookup_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) :
    MonteCarloNumber.flavor k = some x.record.toAdditiveQuantumNumbers :=
  (catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)).2.2.1

/-- The charge of an entry, which is the one the mass-and-width file prints, is the charge that
the quantum-number table lists for its Monte Carlo number. -/
theorem quantumNumbers?_bind_charge3_of_mem_lookup_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) :
    (quantumNumbers? k).bind (·.charge3) = some x.record.charge3 :=
  (catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)).2.2.2.1

/-! ### Spin, `J^{PC}` and widths -/

/-- The Monte Carlo number of an entry encodes no spin exactly when it is at most `25`, that is,
for the quarks, the leptons and the gauge and Higgs bosons. -/
theorem twoJ_eq_none_iff_of_mem_catalogue {k : ℤ} (hk : k ∈ catalogue) :
    MonteCarloNumber.twoJ k = none ↔ k ≤ 25 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (AList.lookup_isSome.mpr hk)
  obtain ⟨-, -, -, -, hnone, -⟩ :=
    catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)
  exact hnone

/-- The spin encoded in the Monte Carlo number of an entry is the listed one, except for the
elementary particles, whose numbers encode no spin, and for five charmed baryons: the `Λ_c(2625)⁺`
(`104122`) and the two charge states each of the `Ξ_c(2790)` (`104314`, `104324`) and of the
`Ξ_c(2815)` (`104312`, `104322`). -/
theorem twoJ_eq_some_iff_of_mem_lookup_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) :
    MonteCarloNumber.twoJ k = some x.record.twoJ ↔
      25 < k ∧ k ∉ [104122, 104312, 104314, 104322, 104324] := by
  obtain ⟨-, -, -, -, hnone, hne, -⟩ := catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)
  rw [← not_le, ← hnone]
  cases hj : MonteCarloNumber.twoJ k with
  | none => simp
  | some j => simp [← hne j hj]

/-- No entry of the catalogue has a `J^{PC}` that is unattainable for a quark-antiquark pair. The
neutral state with `J^{PC} = 1^{-+}` in the quantum-number table (`9010113`) has no entry, because
the flavour assignment is undefined on its Monte Carlo number. -/
theorem not_hasUnattainableJPC_of_mem_lookup_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) : ¬ x.record.HasUnattainableJPC := by
  obtain ⟨-, -, -, -, -, -, hJPC, -⟩ :=
    catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)
  exact hJPC

/-- No entry of the catalogue has a width quoted as a limit. -/
theorem inr_notMem_width_of_mem_lookup_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) (l : Limit) : .inr l ∉ x.width := by
  obtain ⟨-, -, -, -, -, -, -, -, hwidth⟩ :=
    catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)
  exact fun hl => by simpa using (hwidth _ hl).1

/-- Every width in the catalogue is nonnegative, and so is the lower end of its interval at
multiplier one. -/
theorem lower_one_nonneg_of_inl_mem_width_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) {w : Measured} (hw : .inl w ∈ x.width) : 0 ≤ w.lower 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hwidth⟩ :=
    catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)
  exact (hwidth _ hw).2 w rfl

/-- The entries with a tabulated width of zero are the electron (`11`), the gluon (`21`), the photon
(`22`) and the proton (`2212`). An entry whose width the file leaves blank, such as that of a
neutrino, has no width rather than a zero one. -/
theorem exists_inl_mem_width_value_eq_zero_iff_of_mem_lookup_catalogue {k : ℤ} {x : Species}
    (hx : x ∈ catalogue.lookup k) :
    (∃ w, .inl w ∈ x.width ∧ w.value = 0) ↔ k ∈ [11, 21, 22, 2212] := by
  obtain ⟨-, -, -, -, -, -, -, hzero, -⟩ :=
    catalogue_checks.2 ⟨k, x⟩ (AList.mem_lookup_iff.mp hx)
  simpa [Option.map_eq_some_iff, Option.bind_eq_some_iff, Sum.getLeft?_eq_some_iff] using hzero

/-! ### Examples -/

-- The proton: `J^P = 1/2⁺`, isospin one half, and a mass of 0.938 272 089 43(29) GeV, given by its
-- central value and the endpoints of its interval at multiplier one.
example : (catalogue.lookup 2212).map (·.record) = some
      { charge3 := 3, baryon3 := 3, lepton := 0, strangeness := 0, charm := 0, bottomness := 0,
        topness := 0, twoJ := 1, parity := some 1, cParity := none, gParity := none,
        twoI := some 1 } ∧
    ((catalogue.lookup 2212).bind Species.mass).map (fun m => (m.value, m.lower 1, m.upper 1)) =
      some (0.93827208943, 0.93827208914, 0.93827208972) := by
  decide +kernel

-- The neutral and the charged `ρ(770)` are separate entries. The three charge states form an
-- isospin triplet, and only the neutral one has a C-parity although the quantum-number table
-- prints one on both rows.
example :
    ((catalogue.lookup 113).bind Species.mass).map Measured.value ≠
      ((catalogue.lookup 213).bind Species.mass).map Measured.value ∧
    catalogue.IsIsospinMultiplet {213, 113, -213} ∧
    (catalogue.lookup 113).bind (·.record.cParity) = some (-1) ∧
    (catalogue.lookup 213).bind (·.record.cParity) = none ∧
    ((quantumNumbers? 213).bind (·.cColumn)) = some (.value (-1)) := by
  decide +kernel

-- The quantum-number table lists a neutral state with `J^{PC} = 1^{-+}`, which no quark-antiquark
-- pair attains, under a number without a flavour assignment. It therefore has no entry.
example :
    (quantumNumbers? 9010113).map (fun f => (f.spin, f.parity, f.cColumn)) =
      some (some (.value (.exact 2)), some (.value (-1)), some (.value 1)) ∧
    ¬ (⟨1, -1, 1⟩ : QFT.Quarkonium.QuantumNumbers).QqbarAttainable ∧
    9010113 ∉ catalogue := by
  decide +kernel

end EpsilonEridani.Particles.PDG.Edition2026
