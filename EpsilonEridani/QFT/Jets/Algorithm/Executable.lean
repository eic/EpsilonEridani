/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Generator.Jets
import EpsilonEridani.Mathematics.DataStructures.List.Basic
import Mathlib.Tactic.Common

/-!
# Fuel adequacy of the executable Durham clustering

`EpsilonEridani.Generator.clusterTo` and `EpsilonEridani.Generator.mergeScales` run the exclusive
Durham algorithm on an array of momenta by a recursion bounded by a fuel argument, and
`EpsilonEridani.Generator.durhamJets` supplies the number of partons as fuel. This file proves
that this fuel is adequate, so the bound never truncates the clustering: every merge removes the
two merged entries and appends their sum, so the array shortens by one at each step and at most
`n - 1` merges are possible for `n` partons.

The statements concern only the structure of the recursion, not the floating-point values of
the distances `EpsilonEridani.Generator.durhamY`: which pair is merged is left entirely to
`EpsilonEridani.Generator.closestPair`.

## Main statements

* `closestPair_eq_none_iff`, `lt_and_lt_size_of_closestPair_eq_some`: `closestPair` returns a
  pair of valid indices `i < j` exactly when there are at least two entries.
* `eq_durhamY_of_closestPair_eq_some`: the scale returned with the pair is its Durham distance.
* `mergeClosest_eq_some_iff`: a merge combines the closest pair and keeps the other entries.
* `size_add_one_of_mergeClosest_eq_some`, `two_le_size_of_mergeClosest_eq_some`: a merge needs at
  least two entries and shortens the array by one.
* `clusterTo_eq_of_size_le_add_one`: once the fuel is at least one less than the number of
  entries, more fuel does not change the result of `clusterTo`, so
  `clusterTo_eq_clusterTo_of_size_le` any two such fuels agree; in particular
  `durhamJets_eq_clusterTo`.
* `lt_of_mergeClosest_clusterTo_eq_some` and `lt_of_mergeClosest_durhamJets_eq_some`: with
  adequate fuel the output is a stopping point of the recursion itself, with no closest pair at a
  scale at or below the cut.
* `size_mergeScales`: `n` partons give exactly `n - 1` merge scales.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
-/

public section

namespace EpsilonEridani.Generator

open EpsilonEridani.Numerics

variable {ps : Array FourMom} {q2 : Float}

/-- The inner step of `closestPair` at the outer index `i`: the pair `(i, j)` replaces the best
pair found so far when `i < j` and it is strictly closer. -/
private def closestPairStep (ps : Array FourMom) (q2 : Float) (i : Nat)
    (best : Option (Float × Nat × Nat)) (j : Nat) : Option (Float × Nat × Nat) :=
  if i < j then
    let y := durhamY ps[i]! ps[j]! q2
    match best with
    | none => some (y, i, j)
    | some b => if y < b.1 then some (y, i, j) else best
  else best

-- `closestPairStep` mirrors the inner fold of `closestPair` (in `EpsilonEridani.Generator.Jets`);
-- this `rfl` is the check that the copy still matches the implementation.
private theorem closestPair_eq_foldl : closestPair ps q2 = (List.range ps.size).foldl
    (fun best i => (List.range ps.size).foldl (closestPairStep ps q2 i) best) none := rfl

/-- A step of `closestPair` either keeps the best pair so far or replaces it by `(i, j)` with
`i < j`. -/
private theorem closestPairStep_eq_or (i : Nat) (best : Option (Float × Nat × Nat)) (j : Nat) :
    closestPairStep ps q2 i best j = best ∨
      i < j ∧ closestPairStep ps q2 i best j = some (durhamY ps[i]! ps[j]! q2, i, j) := by
  unfold closestPairStep
  split
  · rcases best with _ | b
    · simp_all
    · dsimp only
      split <;> simp_all
  · simp

/-- A step of `closestPair` at a pair `i < j` has a best pair, and a step never loses one. -/
private theorem isSome_closestPairStep {i j : Nat} {best : Option (Float × Nat × Nat)}
    (h : best.isSome ∨ i < j) : (closestPairStep ps q2 i best j).isSome := by
  unfold closestPairStep
  split
  · rcases best with _ | b
    · rfl
    · dsimp only
      split <;> rfl
  · exact h.resolve_right ‹_›

/-- A fold of steps of `closestPair` never loses a best pair. -/
private theorem isSome_foldl_closestPairStep {i : Nat} {l : List Nat}
    {best : Option (Float × Nat × Nat)} (h : best.isSome) :
    (l.foldl (closestPairStep ps q2 i) best).isSome :=
  List.foldlRecOn (motive := fun o : Option (Float × Nat × Nat) => o.isSome) _ _ h
    fun _ hb _ _ => isSome_closestPairStep (.inl hb)

/-- Invariant of `closestPair`: a property of `none` and of every candidate `some (y, i, j)` with
`i < j < ps.size` holds of the result. -/
private theorem closestPair_induction (P : Option (Float × Nat × Nat) → Prop) (h0 : P none)
    (hstep : ∀ i j, i < j → j < ps.size → P (some (durhamY ps[i]! ps[j]! q2, i, j))) :
    P (closestPair ps q2) := by
  rw [closestPair_eq_foldl]
  refine List.foldlRecOn (motive := P) _ _ h0 fun best hbest i _ => ?_
  refine List.foldlRecOn (motive := P) _ _ hbest fun best hbest j hj => ?_
  rcases closestPairStep_eq_or (ps := ps) (q2 := q2) i best j with hs | ⟨hij, hs⟩ <;> rw [hs]
  · exact hbest
  · exact hstep i j hij (List.mem_range.1 hj)

/-- `closestPair` finds no pair exactly when there are fewer than two entries. -/
@[simp]
theorem closestPair_eq_none_iff : closestPair ps q2 = none ↔ ps.size < 2 := by
  refine ⟨fun h => Nat.lt_of_not_le fun hn => ?_, fun hn => ?_⟩
  · -- the step at the pair `(0, 1)` finds a pair, and no later step loses it
    rw [← Option.not_isSome_iff_eq_none, closestPair_eq_foldl] at h
    apply h
    refine List.foldl_of_mem (Q := fun o : Option (Float × Nat × Nat) => o.isSome) (x := 0)
      (List.mem_range.2 (by omega)) (fun b => ?_) (fun b hb i _ => ?_) none
    · exact List.foldl_of_mem (Q := fun o : Option (Float × Nat × Nat) => o.isSome) (x := 1)
        (List.mem_range.2 (by omega)) (fun _ => isSome_closestPairStep (.inr Nat.one_pos))
        (fun _ hb _ _ => isSome_closestPairStep (.inl hb)) b
    · exact isSome_foldl_closestPairStep hb
  · exact closestPair_induction (· = none) rfl fun i j hij hj => by omega

/-- The pair `(i, j)` returned by `closestPair` consists of two valid indices with `i < j`. -/
theorem lt_and_lt_size_of_closestPair_eq_some {y : Float} {i j : Nat}
    (h : closestPair ps q2 = some (y, i, j)) : i < j ∧ j < ps.size := by
  revert h
  refine closestPair_induction (fun o => o = some (y, i, j) → i < j ∧ j < ps.size) (by simp) ?_
  intro a b hab hb h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

/-- The scale returned by `closestPair` is the Durham distance of the returned pair. -/
theorem eq_durhamY_of_closestPair_eq_some {y : Float} {i j : Nat}
    (h : closestPair ps q2 = some (y, i, j)) : y = durhamY ps[i]! ps[j]! q2 := by
  revert h
  refine closestPair_induction (fun o => o = some (y, i, j) → y = durhamY ps[i]! ps[j]! q2)
    (by simp) ?_
  intro a b _ _ h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- `mergeClosest` has nothing to merge exactly when there are fewer than two entries. -/
@[simp]
theorem mergeClosest_eq_none_iff : mergeClosest ps q2 = none ↔ ps.size < 2 := by
  rw [mergeClosest, ← closestPair_eq_none_iff (q2 := q2)]
  split <;> simp_all

/-- `mergeClosest` merges the closest pair `(i, j)`: it returns the scale of that pair together
with the entries at the other indices, in order, followed by the sum of the two merged entries. -/
theorem mergeClosest_eq_some_iff {y : Float} {next : Array FourMom} :
    mergeClosest ps q2 = some (y, next) ↔ ∃ i j, closestPair ps q2 = some (y, i, j) ∧
      next = ((List.range ps.size).filterMap fun k =>
        if k == i || k == j then none else some ps[k]!).toArray.push
          (FourMom.add ps[i]! ps[j]!) := by
  rw [mergeClosest]
  split
  · rename_i hnone
    simp [hnone]
  · rename_i y' i j hij
    simp only [hij, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨i, j, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨i, j, ⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

/-- `mergeClosest` keeps the entry at index `k` exactly when `k` is neither merged index. -/
private theorem isSome_ite_or_eq {i j k : Nat} {a : FourMom} :
    (if k == i || k == j then none else some a).isSome = decide (k ≠ i ∧ k ≠ j) := by
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]

/-- A merge removes the two merged entries and appends their sum, so it shortens the array by
one. -/
theorem size_add_one_of_mergeClosest_eq_some {y : Float} {next : Array FourMom}
    (h : mergeClosest ps q2 = some (y, next)) : next.size + 1 = ps.size := by
  obtain ⟨i, j, hij, rfl⟩ := mergeClosest_eq_some_iff.1 h
  obtain ⟨hlt, hj⟩ := lt_and_lt_size_of_closestPair_eq_some hij
  -- the kept entries are those at the indices other than `i` and `j`
  have hc := List.nodup_range.countP_ne_and_ne (Nat.ne_of_lt hlt)
    (List.mem_range.2 (Nat.lt_trans hlt hj)) (List.mem_range.2 hj)
  simp only [List.length_filterMap_eq_countP, isSome_ite_or_eq, List.length_range,
    Array.size_push, List.size_toArray, hc]
  omega

/-- A merge needs at least two entries. -/
theorem two_le_size_of_mergeClosest_eq_some {y : Float} {next : Array FourMom}
    (h : mergeClosest ps q2 = some (y, next)) : 2 ≤ ps.size :=
  Nat.le_of_not_lt fun hlt => by simp [mergeClosest_eq_none_iff.2 hlt] at h

/-- Fuel adequacy of `clusterTo`: once the fuel `k` is at least one less than the number of
entries, more fuel does not change the result, since every merge shortens the array by one. -/
theorem clusterTo_eq_of_size_le_add_one {yCut : Float} {k k' : Nat} (h : ps.size ≤ k + 1)
    (hk : k ≤ k') : clusterTo ps q2 yCut k' = clusterTo ps q2 yCut k := by
  induction k generalizing ps k' with
  | zero =>
    have hnone : mergeClosest ps q2 = none := mergeClosest_eq_none_iff.2 (by omega)
    cases k' with
    | zero => rfl
    | succ k' => simp [clusterTo, hnone]
  | succ k ih =>
    obtain ⟨k', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [clusterTo, clusterTo]
    split
    · rfl
    · rename_i y next hmerge
      have := size_add_one_of_mergeClosest_eq_some hmerge
      split
      · rfl
      · exact ih (by omega) (by omega)

/-- With fuel `k` at least one less than the number of entries, `clusterTo` stops only where the
recursion itself stops: the result has no closest pair left, or its closest pair is at a scale
above the cut. -/
theorem lt_of_mergeClosest_clusterTo_eq_some {yCut y : Float} {next : Array FourMom} {k : Nat}
    (h : ps.size ≤ k + 1) (hy : mergeClosest (clusterTo ps q2 yCut k) q2 = some (y, next)) :
    yCut < y := by
  induction k generalizing ps with
  | zero =>
    rw [clusterTo, mergeClosest_eq_none_iff.2 (by omega)] at hy
    exact absurd hy (by simp)
  | succ k ih =>
    rw [clusterTo] at hy
    split at hy
    · rename_i hnone
      rw [hnone] at hy
      exact absurd hy (by simp)
    · rename_i y' next' hmerge
      split at hy
      · rename_i hcut
        rw [hmerge, Option.some.injEq, Prod.mk.injEq] at hy
        exact hy.1 ▸ hcut
      · exact ih (by have := size_add_one_of_mergeClosest_eq_some hmerge; omega) hy

/-- Any two fuels at least one less than the number of entries give the same result of
`clusterTo`. -/
theorem clusterTo_eq_clusterTo_of_size_le {yCut : Float} {k k' : Nat} (h : ps.size ≤ k + 1)
    (h' : ps.size ≤ k' + 1) : clusterTo ps q2 yCut k = clusterTo ps q2 yCut k' := by
  rcases Nat.le_total k k' with hk | hk
  · exact (clusterTo_eq_of_size_le_add_one h hk).symm
  · exact clusterTo_eq_of_size_le_add_one h' hk

/-- The exclusive Durham jets are computed with adequate fuel: any fuel at least one less than the
number of partons gives the same jets. -/
theorem durhamJets_eq_clusterTo {l : List FourMom} {yCut : Float} {k : Nat}
    (h : l.length ≤ k + 1) : durhamJets l q2 yCut = clusterTo l.toArray q2 yCut k := by
  rw [durhamJets]
  exact clusterTo_eq_clusterTo_of_size_le (by simp) (by simpa using h)

/-- The exclusive Durham jets are not truncated by the fuel: their closest pair, if any, is at a
scale above the cut. -/
theorem lt_of_mergeClosest_durhamJets_eq_some {l : List FourMom} {yCut y : Float}
    {next : Array FourMom} (hy : mergeClosest (durhamJets l q2 yCut) q2 = some (y, next)) :
    yCut < y := by
  rw [durhamJets_eq_clusterTo (k := l.length) (Nat.le_succ _)] at hy
  exact lt_of_mergeClosest_clusterTo_eq_some (by simp) hy

private theorem size_mergeScales_go {a : Array FourMom} {acc : Array Float} {k : Nat}
    (h : a.size ≤ k + 1) : (mergeScales.go q2 a acc k).size = acc.size + (a.size - 1) := by
  induction k generalizing a acc with
  | zero => rw [mergeScales.go]; omega
  | succ k ih =>
    rw [mergeScales.go]
    split
    · rename_i hnone
      have := mergeClosest_eq_none_iff.1 hnone
      omega
    · rename_i y next hmerge
      have hsize := size_add_one_of_mergeClosest_eq_some hmerge
      have hpair := two_le_size_of_mergeClosest_eq_some hmerge
      rw [ih (by omega), Array.size_push]
      omega

/-- `mergeScales` records every merge: `n` partons give `n - 1` merge scales. -/
@[simp]
theorem size_mergeScales (l : List FourMom) : (mergeScales l q2).size = l.length - 1 := by
  rw [mergeScales, size_mergeScales_go (a := l.toArray) (k := l.length) (by simp)]
  simp

end EpsilonEridani.Generator
