/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Baryons
public import EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Elementary
public import EpsilonEridani.Particles.PDG.Edition2026.MassWidth.FlavoredMesons
public import EpsilonEridani.Particles.PDG.Edition2026.MassWidth.LightMesons
public import EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Quarkonia
public import EpsilonEridani.Particles.PDG.Edition2026.QuantumNumbers

/-!
# The pinned 2026 mass-and-width table

The mass-and-width file of the 2026 *Review of Particle Physics* is carried in the library twice:
as `massWidthLines`, the list of its 232 verbatim data lines, and as `massWidthRows`, the list
of the rows of `PDG.MassWidth.Row` they denote. The first is the source and the second is what
definitions use; `map_parseLine_massWidthLines` proves, by kernel computation, that parsing the
first gives the second. The lines are held in five modules, one for each block of the file, each
with its own kernel-checked agreement:

| module            | lines   | content                                                |
|-------------------|---------|--------------------------------------------------------|
| `Elementary`      | 1–17    | gauge bosons, the Higgs boson, leptons and quarks      |
| `LightMesons`     | 18–69   | light unflavoured mesons                               |
| `FlavoredMesons`  | 70–113  | strange, charmed and bottom mesons                     |
| `Quarkonia`       | 114–144 | charmonium and bottomonium                             |
| `Baryons`         | 145–232 | baryons                                                |

The 43 documentation lines of the file, which begin with `*` and parse to no row, are not
carried. One data line, that of `nu(e)`, ends with six blanks after column 128; it is kept
verbatim, and the parser reads the blanks as padding of the name field.

The catalogue `Edition2026.catalogue` is keyed by the Monte Carlo numbers of the file. These 322
numbers are pairwise distinct (`nodup_flatMap_ids_massWidthRows`), every line lists as many
charges as Monte Carlo numbers (`length_ids_eq_length_charges_of_mem_massWidthRows`) and no
charge twice (`nodup_charges_of_mem_massWidthRows`). These are the hypotheses under which
`MassWidth.chargeStates` succeeds on every line and the lemmas
`MassWidth.nodup_flatMap_id_of_mapM_chargeStates` and `MassWidth.nodup_map_charge3_of_chargeStates`
give distinct keys across lines and distinct charges within a line. Finally, the Monte Carlo
numbers of the file are exactly the keys of the quantum-number table `quantumNumberEntries`
(`flatMap_ids_massWidthRows_perm_quantumNumberEntries_keys`), so every number in one table has a
row in the other. Not every number has an entry in the catalogue, which also omits those without
a flavour assignment or without a single reported spin.

## Main definitions

* `massWidthLines`: the verbatim data lines of `mass_width_2026.txt`.
* `massWidthRows`: the rows they denote.

## Main statements

* `map_parseLine_massWidthLines`: parsing the verbatim lines gives the rows.
* `mem_massWidthRows_iff`: the rows are exactly the parses of the lines.
* `nodup_flatMap_ids_massWidthRows`: the Monte Carlo numbers of the file are pairwise distinct.
* `flatMap_ids_massWidthRows_perm_quantumNumberEntries_keys`: they are the keys of the
  quantum-number table.

## References

* Particle Data Group, `mass_width_2026.txt`, "Masses, widths, and MC ID numbers from 2026
  edition of RPP", <https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt>, generated
  11-May-2026 by the Berkeley Particle Data Group from the Review of Particle Physics database,
  as its header states. SHA-256 of the published file:
  `bc0f63b6ad65657ecacaa9d5df87b06a4076d7e3a14372bf9052b58fab62ac17`.
* The data are those of the Particle Data Group, F. Takahashi et al., *Review of Particle
  Physics*, Int. J. Mod. Phys. A **41**, 2630011 (2026),
  [DOI 10.1142/S0217751X26300115](https://doi.org/10.1142/S0217751X26300115), reproduced under the
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) licence. The Lean transcription
  splits each line in two to respect the line-length limit and pairs it with its row.
-/

@[expose] public section

namespace EpsilonEridani.Particles.PDG.Edition2026

open MassWidth (Row parseLine)

/-- The 232 data lines of `mass_width_2026.txt`, verbatim and in the file's order. -/
def massWidthLines : List String :=
  elementaryMassWidthLines ++ lightMesonMassWidthLines ++ flavoredMesonMassWidthLines ++
    quarkoniumMassWidthLines ++ baryonMassWidthLines

/-- The rows of the data lines of `mass_width_2026.txt`, in the order of `massWidthLines`. -/
def massWidthRows : List Row :=
  elementaryMassWidthRows ++ lightMesonMassWidthRows ++ flavoredMesonMassWidthRows ++
    quarkoniumMassWidthRows ++ baryonMassWidthRows

/-- Parsing the verbatim data lines of `mass_width_2026.txt` gives the rows of the table. -/
theorem map_parseLine_massWidthLines :
    massWidthLines.map (fun l => parseLine l.toList) = massWidthRows.map some := by
  simp only [massWidthLines, massWidthRows, List.map_append,
    map_parseLine_elementaryMassWidthLines, map_parseLine_lightMesonMassWidthLines,
    map_parseLine_flavoredMesonMassWidthLines, map_parseLine_quarkoniumMassWidthLines,
    map_parseLine_baryonMassWidthLines]

/-- The file has 232 data lines. -/
@[simp]
theorem length_massWidthLines : massWidthLines.length = 232 := by
  decide +kernel

/-- The rows of the table are exactly the parses of the data lines of the file. -/
theorem mem_massWidthRows_iff {r : Row} :
    r ∈ massWidthRows ↔ ∃ l ∈ massWidthLines, parseLine l.toList = some r := by
  rw [← List.mem_map_of_injective (Option.some_injective _), ← map_parseLine_massWidthLines,
    List.mem_map]

/-- The Monte Carlo numbers of the file are pairwise distinct, across lines as well as within a
line. -/
theorem nodup_flatMap_ids_massWidthRows : (massWidthRows.flatMap Row.ids).Nodup := by
  decide +kernel

/-- Every line of the file lists as many charges as Monte Carlo numbers. -/
theorem length_ids_eq_length_charges_of_mem_massWidthRows {r : Row} (hr : r ∈ massWidthRows) :
    r.ids.length = r.charges.length := by
  -- `decide` evaluates the bounded quantifier over the rows, so the row is quantified first.
  revert r
  decide +kernel

/-- No line of the file lists a charge twice. -/
theorem nodup_charges_of_mem_massWidthRows {r : Row} (hr : r ∈ massWidthRows) :
    r.charges.Nodup := by
  -- `decide` evaluates the bounded quantifier over the rows, so the row is quantified first.
  revert r
  decide +kernel

/-- The Monte Carlo numbers of the mass-and-width file are, up to order, the keys of the
quantum-number table of the 2026 database. -/
theorem flatMap_ids_massWidthRows_perm_quantumNumberEntries_keys :
    (massWidthRows.flatMap Row.ids).Perm quantumNumberEntries.keys := by
  decide +kernel

/-- A Monte Carlo number has an entry in the quantum-number table exactly when it appears on a
line of the mass-and-width file. -/
theorem mem_quantumNumberEntries_iff {k : ℤ} :
    k ∈ quantumNumberEntries ↔ ∃ r ∈ massWidthRows, k ∈ r.ids := by
  rw [AList.mem_keys, ← flatMap_ids_massWidthRows_perm_quantumNumberEntries_keys.mem_iff,
    List.mem_flatMap]

end EpsilonEridani.Particles.PDG.Edition2026
