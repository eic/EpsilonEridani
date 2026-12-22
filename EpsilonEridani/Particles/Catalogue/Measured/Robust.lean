/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Measured.Basic
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-!
# Robust predicates on families of measured quantities

A predicate on a family of real quantities holds robustly when it holds for every independent
assignment of values within the measured intervals. For a finite family and a predicate monotone
or antitone in each coordinate on the box, it suffices to check a single corner of the box.
The directions may vary with the coordinate. The corner has rational coordinates, so a predicate
whose restriction to rational inputs is decidable gives a decidable robust test.

This reduces uncertainty comparisons involving several measured inputs to endpoint arithmetic.
-/

public section

namespace EpsilonEridani.Particles.Catalogue.Measured

variable {ι : Type*} (m : ι → Measured) (k : ℚ≥0)

/-- The robust form of a predicate on a family of real quantities at multiplier `k`. Each
coordinate may independently take any real value in its measured interval. -/
def Robust (P : (ι → ℝ) → Prop) : Prop :=
  ∀ t : ι → ℝ, (∀ i, t i ∈ (m i).realInterval k) → P t

/-- A robust predicate holds throughout the box of measured intervals. -/
theorem robust_def (P : (ι → ℝ) → Prop) :
    Robust m k P ↔ ∀ t : ι → ℝ, (∀ i, t i ∈ (m i).realInterval k) → P t := (Iff.rfl)

variable {m k} in
/-- A robust predicate at one multiplier also holds at any smaller multiplier. -/
theorem Robust.of_le {P : (ι → ℝ) → Prop} {k' : ℚ≥0} (hk : k ≤ k') (h : Robust m k' P) :
    Robust m k P := fun t ht => h t fun i => (m i).realInterval_monotone hk (ht i)

/-- At multiplier zero, a robust predicate is precisely the predicate at the central values. -/
@[simp] theorem robust_zero_iff (P : (ι → ℝ) → Prop) :
    Robust m 0 P ↔ P (fun i => (m i).value) := by
  refine ⟨fun h => h _ fun i => (m i).value_mem_realInterval 0, ?_⟩
  intro h t ht
  have heq : t = fun i => ((m i).value : ℝ) := funext fun i => by simpa using ht i
  rwa [heq]

/-- The corner at which a coordinatewise monotone predicate is hardest to satisfy. Coordinates
where `increasing` is true use their lower endpoints, and the remaining coordinates use their
upper endpoints. The coordinates are rational, preserving exact arithmetic. -/
@[expose] def corner (increasing : ι → Bool) (i : ι) : ℚ :=
  if increasing i then (m i).lower k else (m i).upper k

@[simp] theorem corner_eq_lower (increasing : ι → Bool) {i : ι} (hi : increasing i = true) :
    corner m k increasing i = (m i).lower k := by simp [corner, hi]

@[simp] theorem corner_eq_upper (increasing : ι → Bool) {i : ι} (hi : increasing i = false) :
    corner m k increasing i = (m i).upper k := by simp [corner, hi]

/-- At multiplier zero, every corner is the family of central values. -/
@[simp] theorem corner_zero (increasing : ι → Bool) (i : ι) :
    corner m 0 increasing i = (m i).value := by simp [corner]

/-- Every coordinate of a corner belongs to its rational measured interval. -/
theorem corner_mem_interval (increasing : ι → Bool) (i : ι) :
    corner m k increasing i ∈ (m i).interval k := by
  cases hi : increasing i <;> simp [corner, hi]

/-- Every coordinate of a corner, cast to `ℝ`, belongs to its real measured interval. -/
theorem corner_mem_realInterval (increasing : ι → Bool) (i : ι) :
    (corner m k increasing i : ℝ) ∈ (m i).realInterval k := by
  simpa only [mem_realInterval, mem_interval, Rat.cast_le] using
    corner_mem_interval m k increasing i

/-- For a finite family, a predicate monotone in the coordinates marked true by `increasing`
and antitone in the other coordinates holds robustly exactly when it holds at `corner`.
The monotonicity hypotheses are required only inside the box of measured intervals. -/
theorem robust_iff_corner [Finite ι] [DecidableEq ι] (increasing : ι → Bool)
    {P : (ι → ℝ) → Prop}
    (hmono : ∀ i, increasing i = true → ∀ t : ι → ℝ,
      (∀ j, t j ∈ (m j).realInterval k) →
        MonotoneOn (fun a => P (Function.update t i a)) ((m i).realInterval k))
    (hanti : ∀ i, increasing i = false → ∀ t : ι → ℝ,
      (∀ j, t j ∈ (m j).realInterval k) →
        AntitoneOn (fun a => P (Function.update t i a)) ((m i).realInterval k)) :
    Robust m k P ↔ P (fun i => (corner m k increasing i : ℝ)) := by
  let := Fintype.ofFinite ι
  let c : ι → ℝ := fun i => (corner m k increasing i : ℝ)
  have hc : ∀ i, c i ∈ (m i).realInterval k := corner_mem_realInterval m k increasing
  refine ⟨fun h => h c hc, ?_⟩
  intro h t ht
  -- Replace one corner coordinate at a time by the arbitrary value in that coordinate.
  have hp (s : Finset ι) : P (s.piecewise t c) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert i s hi ih =>
      let u := s.piecewise t c
      have hu : ∀ j, u j ∈ (m j).realInterval k := fun j =>
        s.piecewise_cases t c (· ∈ (m j).realInterval k) (ht j) (hc j)
      have hui : u i = c i := s.piecewise_eq_of_notMem t c hi
      have huP : P (Function.update u i (u i)) := by simpa using ih
      rw [Finset.piecewise_insert]
      cases hd : increasing i
      · have hle : t i ≤ u i := by
          rw [hui]
          simpa [c, corner_eq_upper m k increasing hd] using
            (((m i).mem_realInterval k).mp (ht i)).2
        exact hanti i hd u hu (ht i) (hu i) hle huP
      · have hle : u i ≤ t i := by
          rw [hui]
          simpa [c, corner_eq_lower m k increasing hd] using
            (((m i).mem_realInterval k).mp (ht i)).1
        exact hmono i hd u hu (hu i) (ht i) hle huP
  simpa using hp Finset.univ

/-! ### Example: a product bounded by a third measured quantity -/

-- The two factors have nonnegative allowed values, so the product bound is antitone in each
-- factor and monotone in the quantity bounding the product. The resulting comparison uses only
-- rational arithmetic, including when a factor has zero lower endpoint.
example (m : Fin 3 → Measured) (k : ℚ≥0) (h₀ : 0 ≤ (m 0).lower k)
    (h₁ : 0 ≤ (m 1).lower k) :
    Robust m k (fun t => t 0 * t 1 ≤ t 2) ↔
      (m 0).upper k * (m 1).upper k ≤ (m 2).lower k := by
  let increasing : Fin 3 → Bool := fun i => i == 2
  refine (robust_iff_corner m k increasing (P := fun t => t 0 * t 1 ≤ t 2) ?_ ?_).trans ?_
  · intro i hi t _ a ha b hb hab hp
    fin_cases i
    · simp [increasing] at hi
    · simp [increasing] at hi
    · have hle : t 0 * t 1 ≤ a := by simpa [Function.update] using hp
      simpa [Function.update] using hle.trans hab
  · intro i hi t ht a ha b hb hab hp
    have ht₀ : 0 ≤ t 0 := (by exact_mod_cast h₀ : (0 : ℝ) ≤ (m 0).lower k).trans
      (((m 0).mem_realInterval k).mp (ht 0)).1
    have ht₁ : 0 ≤ t 1 := (by exact_mod_cast h₁ : (0 : ℝ) ≤ (m 1).lower k).trans
      (((m 1).mem_realInterval k).mp (ht 1)).1
    fin_cases i
    · have hle : b * t 1 ≤ t 2 := by simpa [Function.update] using hp
      simpa [Function.update] using (mul_le_mul_of_nonneg_right hab ht₁).trans hle
    · have hle : t 0 * b ≤ t 2 := by simpa [Function.update] using hp
      simpa [Function.update] using (mul_le_mul_of_nonneg_left hab ht₀).trans hle
    · simp [increasing] at hi
  · simp [corner, increasing, ← Rat.cast_mul]

end EpsilonEridani.Particles.Catalogue.Measured
