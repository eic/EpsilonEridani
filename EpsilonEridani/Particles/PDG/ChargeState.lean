/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.MonteCarloNumber
public import Mathlib.Data.List.Nodup

/-!
# Charge states in PDG mass-and-width rows

A mass-and-width row lists Monte Carlo codes and printed charges in corresponding order.
`MassWidth.chargeStates` pairs those columns before discarding codes for which the Monte
Carlo numbering scheme cannot supply additive quantum numbers. Each retained state provides
both the printed charge and the decoded flavour assignment so that a catalogue can check
their agreement with the separate quantum-number table.

The retained keys and printed charges are sublists of the corresponding source columns.
Consequently, a row with distinct printed charges gives distinct charges in the catalogue,
and rows with disjoint key columns cannot contribute the same key.

## References

* Particle Data Group, *Review of Particle Physics* (2026), header of
  [mass_width_2026.txt](https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt).
-/

public section

namespace EpsilonEridani.Particles.PDG.MassWidth

open Catalogue

/-- A charge state listed in a mass-and-width row whose Monte Carlo code supplies a flavour
assignment. The printed charge is kept independently of the assignment. -/
@[ext]
structure ChargeState where
  /-- The Monte Carlo code. -/
  id : ℤ
  /-- The charge from the name column, in thirds of the elementary charge. -/
  charge3 : ℤ
  /-- The code has a flavour assignment. -/
  flavor_isSome : (MonteCarloNumber.flavor id).isSome

/-- The additive quantum numbers decoded from the state's Monte Carlo code. -/
@[expose]
def ChargeState.flavor (s : ChargeState) : AdditiveQuantumNumbers :=
  (MonteCarloNumber.flavor s.id).get s.flavor_isSome

/-- Decoding the code of a retained state returns its flavour assignment. -/
@[simp]
theorem ChargeState.flavor_id (s : ChargeState) :
    MonteCarloNumber.flavor s.id = some s.flavor :=
  (Option.some_get s.flavor_isSome).symm

/-- Pair the codes with the printed charges at the same positions and keep the pairs with a
flavour assignment. Unequal column lengths give a failure. -/
@[expose]
def chargeStates (ids charges : List ℤ) : Option (List ChargeState) :=
  if ids.length = charges.length then
    some <| (ids.zip charges).filterMap fun p =>
      if h : (MonteCarloNumber.flavor p.1).isSome then some ⟨p.1, p.2, h⟩ else none
  else none

/-- The charge-state decoder fails exactly when the columns have unequal lengths. -/
@[simp]
theorem chargeStates_eq_none_iff {ids charges : List ℤ} :
    chargeStates ids charges = none ↔ ids.length ≠ charges.length := by
  by_cases h : ids.length = charges.length <;> simp [chargeStates, h]

/-- A row has a charge-state list exactly when its two columns have the same length. -/
@[simp]
theorem isSome_chargeStates_iff {ids charges : List ℤ} :
    (chargeStates ids charges).isSome ↔ ids.length = charges.length := by
  rw [Option.isSome_iff_ne_none, ne_eq, chargeStates_eq_none_iff, not_not]

/-- The output preserves the source pairing and order, omitting precisely the codes outside
the domain of the flavour assignment. -/
theorem map_id_charge3_of_chargeStates {ids charges : List ℤ} {states : List ChargeState}
    (h : chargeStates ids charges = some states) :
    states.map (fun s => (s.id, s.charge3)) =
      (ids.zip charges).filter (fun p => (MonteCarloNumber.flavor p.1).isSome) := by
  have hlen : ids.length = charges.length :=
    isSome_chargeStates_iff.mp (by simp [h])
  simp only [chargeStates, ite_eq_left hlen, Option.some.injEq] at h
  rw [← h, List.map_filterMap, ← List.filterMap_eq_filter]
  congr 1
  funext p
  by_cases hp : (MonteCarloNumber.flavor p.1).isSome <;>
    simp [Option.guard, hp]

/-- A supported charge state occurs exactly when the code and the printed charge occur at
one common source position. -/
theorem mem_of_chargeStates_iff {ids charges : List ℤ} {states : List ChargeState}
    (h : chargeStates ids charges = some states) {s : ChargeState} :
    s ∈ states ↔ ∃ i : ℕ, ids[i]? = some s.id ∧ charges[i]? = some s.charge3 := by
  have hmap : (s.id, s.charge3) ∈ states.map (fun t => (t.id, t.charge3)) ↔ s ∈ states := by
    simp only [List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨t, ht, hid, hq⟩ => ChargeState.ext hid hq ▸ ht, fun hs => ⟨s, hs, rfl, rfl⟩⟩
  rw [← hmap, map_id_charge3_of_chargeStates h, List.mem_filter]
  simp only [s.flavor_isSome, and_true, List.mem_iff_getElem?, List.getElem?_zip_eq_some]

/-- A decoded code at a source position supplies an output state at the charge printed there. -/
theorem exists_mem_of_chargeStates {ids charges : List ℤ} {states : List ChargeState}
    (h : chargeStates ids charges = some states) {i : ℕ} {id q : ℤ}
    (hid : ids[i]? = some id) (hq : charges[i]? = some q)
    (hf : (MonteCarloNumber.flavor id).isSome) :
    ∃ s ∈ states, s.id = id ∧ s.charge3 = q :=
  ⟨⟨id, q, hf⟩, (mem_of_chargeStates_iff h).mpr ⟨i, hid, hq⟩, rfl, rfl⟩

/-- The keys of the resulting charge states form a sublist of the source keys. -/
theorem map_id_sublist_of_chargeStates {ids charges : List ℤ} {states : List ChargeState}
    (h : chargeStates ids charges = some states) :
    List.Sublist (states.map ChargeState.id) ids := by
  have hlen : ids.length = charges.length :=
    isSome_chargeStates_iff.mp (by simp [h])
  have hs := (List.filter_sublist (l := ids.zip charges)
    (p := fun p => (MonteCarloNumber.flavor p.1).isSome)).map Prod.fst
  simpa only [← map_id_charge3_of_chargeStates h, List.map_map, Function.comp_def,
    List.map_fst_zip hlen.le] using hs

/-- The printed charges of the resulting states form a sublist of the source charges. -/
theorem map_charge3_sublist_of_chargeStates {ids charges : List ℤ} {states : List ChargeState}
    (h : chargeStates ids charges = some states) :
    List.Sublist (states.map ChargeState.charge3) charges := by
  have hlen : ids.length = charges.length :=
    isSome_chargeStates_iff.mp (by simp [h])
  have hs := (List.filter_sublist (l := ids.zip charges)
    (p := fun p => (MonteCarloNumber.flavor p.1).isSome)).map Prod.snd
  simpa only [← map_id_charge3_of_chargeStates h, List.map_map, Function.comp_def,
    List.map_snd_zip hlen.ge] using hs

/-- Distinct printed charges in a source row give distinct charges among its retained states. -/
theorem nodup_map_charge3_of_chargeStates {ids charges : List ℤ} {states : List ChargeState}
    (h : chargeStates ids charges = some states) (hq : charges.Nodup) :
    (states.map ChargeState.charge3).Nodup :=
  (map_charge3_sublist_of_chargeStates h).nodup hq

/-- Two rows with disjoint source keys yield disjoint lists of retained keys. -/
theorem disjoint_map_id_of_chargeStates {ids ids' charges charges' : List ℤ}
    {states states' : List ChargeState} (h : chargeStates ids charges = some states)
    (h' : chargeStates ids' charges' = some states') (hids : ids.Disjoint ids') :
    (states.map ChargeState.id).Disjoint (states'.map ChargeState.id) :=
  List.disjoint_of_subset_right (map_id_sublist_of_chargeStates h').subset
    (List.disjoint_of_subset_left (map_id_sublist_of_chargeStates h).subset hids)

/-- If the flattened key columns of a file have no repetitions, all retained keys are distinct,
including across source rows. Each input pair holds a row's key and charge columns. -/
theorem nodup_flatMap_id_of_mapM_chargeStates {rows : List (List ℤ × List ℤ)}
    {states : List (List ChargeState)}
    (h : rows.mapM (fun (ids, charges) => chargeStates ids charges) = some states)
    (hkeys : (rows.flatMap Prod.fst).Nodup) :
    (states.flatMap (List.map ChargeState.id)).Nodup := by
  suffices hs : List.Sublist (states.flatMap (List.map ChargeState.id)) (rows.flatMap Prod.fst) from
    hs.nodup hkeys
  clear hkeys
  induction rows generalizing states with
  | nil => simp_all
  | cons row rows ih =>
    obtain ⟨ids, charges⟩ := row
    cases hrow : chargeStates ids charges with
    | none => simp [hrow] at h
    | some rowStates =>
      cases hrows : rows.mapM (fun (ids, charges) => chargeStates ids charges) with
      | none => simp [hrow, hrows] at h
      | some restStates =>
        obtain rfl : rowStates :: restStates = states := by simpa [hrow, hrows] using h
        exact (map_id_sublist_of_chargeStates hrow).append (ih hrows)

-- The three charge states on the PDG line for Sigma(1660), with charges in thirds.
example :
    (chargeStates [13112, 13212, 13222] [-3, 0, 3]).map
      (List.map fun s => (s.id, s.charge3, s.flavor.charge3)) =
      some [(13112, -3, -3), (13212, 0, 0), (13222, 3, 3)] := by
  decide +kernel

-- An omitted neutral-kaon code does not shift the charge paired with the next code.
example :
    (chargeStates [310, 211] [0, 3]).map (List.map fun s => (s.id, s.charge3)) =
      some [(211, 3)] := by
  decide +kernel

-- Misaligned columns fail the check.
example : (chargeStates [211, 111] [3]).isNone = true := by
  decide +kernel

end EpsilonEridani.Particles.PDG.MassWidth
