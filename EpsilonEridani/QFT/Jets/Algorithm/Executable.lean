/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Generator.Jets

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
* `size_add_one_of_mergeClosest_eq_some`: a merge shortens the array by one.
* `clusterTo_eq_of_size_le_add_one`: once the fuel is at least one less than the number of
  entries, more fuel does not change the result of `clusterTo`; in particular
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

/-- `closestPair` finds no pair exactly when there are fewer than two entries. -/
@[simp]
theorem closestPair_eq_none_iff : closestPair ps q2 = none ↔ ps.size < 2 := by
  refine ⟨fun h => Nat.lt_of_not_le fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, ps.size = m + 2 := ⟨ps.size - 2, by omega⟩
    rw [closestPair, hm] at h
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.lt_irrefl,
      Nat.lt_add_one, ↓reduceIte, Nat.not_succ_lt_self] at h
    -- the step `j = m + 1` of the outer step `i = m` finds a pair; every later step keeps one
    rw [← Option.not_isSome_iff_eq_none] at h
    refine h (List.foldlRecOn (motive := fun o => Option.isSome o) _ _ ?_ ?_)
    · split
      · simp
      · rename_i hfound
        split
        · simp
        · simp [hfound]
    · intro b hb j _
      obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hb
      dsimp only
      split
      · split <;> simp
      · simp
  · rw [closestPair]
    apply List.foldlRecOn (motive := fun o : Option (Float × Nat × Nat) => o = none) _ _ rfl
    intro b hb i hi
    apply List.foldlRecOn (motive := fun o : Option (Float × Nat × Nat) => o = none) _ _ hb
    intro b hb j hj
    rw [List.mem_range] at hi hj
    rw [ite_eq_right_iff.2 fun h => by omega, hb]

/-- The pair `(i, j)` returned by `closestPair` consists of two valid indices with `i < j`. -/
theorem lt_and_lt_size_of_closestPair_eq_some {y : Float} {i j : Nat}
    (h : closestPair ps q2 = some (y, i, j)) : i < j ∧ j < ps.size := by
  rw [closestPair] at h
  revert h
  apply List.foldlRecOn (motive := fun o : Option (Float × Nat × Nat) =>
    ∀ y a b, o = some (y, a, b) → a < b ∧ b < ps.size) _ _ (by simp) _ y i j
  intro best hbest k _
  apply List.foldlRecOn (motive := fun o : Option (Float × Nat × Nat) =>
    ∀ y a b, o = some (y, a, b) → a < b ∧ b < ps.size) _ _ hbest
  intro best hbest l hl y a b h
  rw [List.mem_range] at hl
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · exact hbest y a b h
  · exact hbest y a b h

/-- `mergeClosest` has nothing to merge exactly when there are fewer than two entries. -/
@[simp]
theorem mergeClosest_eq_none_iff : mergeClosest ps q2 = none ↔ ps.size < 2 := by
  rw [mergeClosest, ← closestPair_eq_none_iff (q2 := q2)]
  split <;> simp_all

/-- A merge removes the two merged entries and appends their sum, so it shortens the array by
one. -/
theorem size_add_one_of_mergeClosest_eq_some {y : Float} {next : Array FourMom}
    (h : mergeClosest ps q2 = some (y, next)) : next.size + 1 = ps.size := by
  rw [mergeClosest] at h
  split at h
  · simp at h
  · rename_i y' i j hij
    obtain ⟨hlt, hj⟩ := lt_and_lt_size_of_closestPair_eq_some hij
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, Array.size_push, List.size_toArray, List.length_filterMap_eq_countP]
    -- the indices below `n` other than `i` and `j`
    have hcount (n : Nat) : (List.range n).countP (fun k => !(k == i || k == j)) +
        (if i < n then 1 else 0) + (if j < n then 1 else 0) = n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.countP_append, List.countP_singleton]
        by_cases hi : n = i <;> by_cases hj : n = j <;> simp [hi, hj] at ih ⊢ <;> grind
    have := hcount ps.size
    simp only [hj, Nat.lt_trans hlt hj, ite_true] at this
    refine (congrArg (· + 1 + 1) (List.countP_congr fun k _ => ?_)).trans this
    split <;> simp_all <;> omega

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

/-- The exclusive Durham jets are computed with adequate fuel: any fuel at least one less than the
number of partons gives the same jets. -/
theorem durhamJets_eq_clusterTo {l : List FourMom} {yCut : Float} {k : Nat}
    (h : l.length ≤ k + 1) : durhamJets l q2 yCut = clusterTo l.toArray q2 yCut k := by
  rw [durhamJets]
  dsimp only
  rw [clusterTo_eq_of_size_le_add_one (k := l.length - 1) (k' := l.toArray.size) (by simp; omega)
    (by simp), clusterTo_eq_of_size_le_add_one (k := l.length - 1) (k' := k) (by simp; omega)
    (by omega)]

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
      have hpair : ¬ a.size < 2 := fun hlt => by
        rw [← mergeClosest_eq_none_iff (q2 := q2), hmerge] at hlt
        exact absurd hlt (by simp)
      rw [ih (by omega), Array.size_push]
      omega

/-- `mergeScales` records every merge: `n` partons give `n - 1` merge scales. -/
theorem size_mergeScales (l : List FourMom) : (mergeScales l q2).size = l.length - 1 := by
  rw [mergeScales, size_mergeScales_go (a := l.toArray) (k := l.length) (by simp)]
  simp

end EpsilonEridani.Generator
