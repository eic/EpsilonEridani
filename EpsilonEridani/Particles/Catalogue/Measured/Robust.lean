/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Measured.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Robust predicates and comparisons of measured quantities

A predicate on a family of real quantities holds robustly when it holds for every independent
assignment of values within the measured intervals. For a finite family and a predicate monotone
or antitone in each coordinate on the box, it suffices to check a single corner of the box.
The directions may vary with the coordinate. The corner has rational coordinates, so a predicate
whose restriction to rational inputs is decidable gives a decidable robust test via
`Robust.decidable`.

This reduces uncertainty comparisons involving several measured inputs to endpoint arithmetic.
The binary form `Robust₂` specializes this construction to relations (`robust₂_iff_robust`).
In particular, `robust₂_lt_iff` and `robust₂_le_iff` reduce robust strict and weak order to
comparisons of rational endpoints. The three-way comparison `threeWay` distinguishes robust strict
order in either direction and a nonempty intersection of the real intervals. These conditions are
exclusive and exhaustive (`robust₂_lt_asymm`, `disjoint_realInterval_iff`), and each is decidable.
-/

public section

namespace EpsilonEridani.Particles.Catalogue.Measured

section Family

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

/-- The selected corner coordinate is the lower or upper endpoint according to its direction. -/
theorem corner_def (increasing : ι → Bool) (i : ι) :
    corner m k increasing i = if increasing i then (m i).lower k else (m i).upper k := (rfl)

@[simp] theorem corner_eq_lower (increasing : ι → Bool) {i : ι} (hi : increasing i = true) :
    corner m k increasing i = (m i).lower k := by simp [corner_def, hi]

@[simp] theorem corner_eq_upper (increasing : ι → Bool) {i : ι} (hi : increasing i = false) :
    corner m k increasing i = (m i).upper k := by simp [corner_def, hi]

/-- At multiplier zero, every corner is the family of central values. -/
@[simp] theorem corner_zero (increasing : ι → Bool) (i : ι) :
    corner m 0 increasing i = (m i).value := by simp [corner_def]

/-- Every coordinate of a corner belongs to its rational measured interval. -/
theorem corner_mem_interval (increasing : ι → Bool) (i : ι) :
    corner m k increasing i ∈ (m i).interval k := by
  cases hi : increasing i <;> simp [hi]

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

/-- A decision procedure for a coordinatewise monotone robust predicate from a decision
procedure at its rational corner. -/
def Robust.decidable [Finite ι] [DecidableEq ι] (increasing : ι → Bool)
    {P : (ι → ℝ) → Prop}
    (hmono : ∀ i, increasing i = true → ∀ t : ι → ℝ,
      (∀ j, t j ∈ (m j).realInterval k) →
        MonotoneOn (fun a => P (Function.update t i a)) ((m i).realInterval k))
    (hanti : ∀ i, increasing i = false → ∀ t : ι → ℝ,
      (∀ j, t j ∈ (m j).realInterval k) →
        AntitoneOn (fun a => P (Function.update t i a)) ((m i).realInterval k))
    [Decidable (P (fun i => (corner m k increasing i : ℝ)))] : Decidable (Robust m k P) :=
  decidable_of_iff _ (robust_iff_corner m k increasing hmono hanti).symm

end Family

variable (x y : Measured) (k : ℚ≥0)

/-! ### Robust statements and the three-way comparison -/

/-- The robust form at multiplier `k` of a relation `P` between two measured quantities: `P s t`
holds for every real `s` in the interval of `x` and every real `t` in the interval of `y`. -/
def Robust₂ (P : ℝ → ℝ → Prop) : Prop :=
  ∀ s ∈ x.realInterval k, ∀ t ∈ y.realInterval k, P s t

/-- The robust form of an arbitrary relation, unfolded. -/
theorem robust₂_def (P : ℝ → ℝ → Prop) :
    x.Robust₂ y k P ↔ ∀ s ∈ x.realInterval k, ∀ t ∈ y.realInterval k, P s t := (Iff.rfl)

/-- Binary robustness is family robustness for the two coordinates of a relation. -/
theorem robust₂_iff_robust (P : ℝ → ℝ → Prop) :
    x.Robust₂ y k P ↔ Robust ![x, y] k (fun t => P (t 0) (t 1)) := by
  simp only [robust₂_def, robust_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · intro h t ht
    exact h _ ht.1 _ ht.2
  · intro h s hs t ht
    simpa using h ![s, t] (by simpa using And.intro hs ht)

variable {x y k} in
/-- A robust statement at a multiplier still holds at every smaller multiplier. -/
theorem Robust₂.of_le {P : ℝ → ℝ → Prop} {k' : ℚ≥0} (hk : k ≤ k') (h : x.Robust₂ y k' P) :
    x.Robust₂ y k P :=
  (robust₂_iff_robust x y k P).mpr (Robust.of_le hk ((robust₂_iff_robust x y k' P).mp h))

/-- The corner reduction for two quantities: a relation antitone in its first argument and
monotone in its second on the measured box holds robustly exactly when it holds at the upper
endpoint of `x` and the lower endpoint of `y`. -/
theorem robust₂_iff_of_antitoneOn_of_monotoneOn {P : ℝ → ℝ → Prop}
    (hP₁ : ∀ t ∈ y.realInterval k, AntitoneOn (P · t) (x.realInterval k))
    (hP₂ : ∀ s ∈ x.realInterval k, MonotoneOn (P s) (y.realInterval k)) :
    x.Robust₂ y k P ↔ P (x.upper k) (y.lower k) :=
  ⟨fun h => h _ (x.upper_mem_realInterval k) _ (y.lower_mem_realInterval k),
    fun h _ hs t ht => hP₁ t ht hs (x.upper_mem_realInterval k) ((x.mem_realInterval k).mp hs).2
      (hP₂ _ (x.upper_mem_realInterval k) (y.lower_mem_realInterval k) ht
        ((y.mem_realInterval k).mp ht).1 h)⟩

/-- Robust strict order is a comparison of endpoints: every value allowed for `x` lies below every
value allowed for `y` exactly when the upper endpoint of `x` lies below the lower endpoint of
`y`. -/
@[simp]
theorem robust₂_lt_iff : x.Robust₂ y k (· < ·) ↔ x.upper k < y.lower k :=
  (x.robust₂_iff_of_antitoneOn_of_monotoneOn y k (P := (· < ·))
    (fun t _ => Antitone.antitoneOn (f := (· < t)) (fun _ _ hs h => hs.trans_lt h) _)
    (fun s _ => Monotone.monotoneOn (f := (s < ·)) (fun _ _ ht h => h.trans_le ht) _)).trans
      Rat.cast_lt

/-- Robust weak order is a comparison of endpoints. -/
@[simp]
theorem robust₂_le_iff : x.Robust₂ y k (· ≤ ·) ↔ x.upper k ≤ y.lower k :=
  (x.robust₂_iff_of_antitoneOn_of_monotoneOn y k (P := (· ≤ ·))
    (fun t _ => Antitone.antitoneOn (f := (· ≤ t)) (fun _ _ hs h => hs.trans h) _)
    (fun s _ => Monotone.monotoneOn (f := (s ≤ ·)) (fun _ _ ht h => h.trans ht) _)).trans
      Rat.cast_le

/-- Robust strict order is asymmetric. -/
theorem robust₂_lt_asymm (h : x.Robust₂ y k (· < ·)) : ¬ y.Robust₂ x k (· < ·) := by
  rw [robust₂_lt_iff] at h ⊢
  have := x.lower_le_upper k
  have := y.lower_le_upper k
  linarith

instance : Decidable (x.Robust₂ y k (· < ·)) :=
  decidable_of_iff _ (x.robust₂_lt_iff y k).symm

instance : Decidable (x.Robust₂ y k (· ≤ ·)) :=
  decidable_of_iff _ (x.robust₂_le_iff y k).symm

/-- The outcome of comparing two measured quantities at a multiplier. -/
inductive ThreeWay
  /-- Every allowed value of the first quantity lies below every allowed value of the second. -/
  | robustlyLess
  /-- Every allowed value of the first quantity lies above every allowed value of the second. -/
  | robustlyGreater
  /-- Neither quantity lies robustly below the other; equivalently, the two real intervals meet.
  This does not exclude robust weak order when the intervals only touch. -/
  | undetermined
  deriving DecidableEq, Repr

/-- The outcome of the comparison with the two quantities exchanged. -/
def ThreeWay.swap : ThreeWay → ThreeWay
  | .robustlyLess => .robustlyGreater
  | .robustlyGreater => .robustlyLess
  | .undetermined => .undetermined

@[simp] theorem ThreeWay.swap_robustlyLess : ThreeWay.robustlyLess.swap = .robustlyGreater := (rfl)

@[simp] theorem ThreeWay.swap_robustlyGreater : ThreeWay.robustlyGreater.swap = .robustlyLess :=
  (rfl)

@[simp] theorem ThreeWay.swap_undetermined : ThreeWay.undetermined.swap = .undetermined := (rfl)

@[simp]
theorem ThreeWay.swap_swap (o : ThreeWay) : o.swap.swap = o := by cases o <;> rfl

/-- The three-way comparison of `x` and `y` at multiplier `k`, computed from the endpoints:
`robustlyLess` when the upper endpoint of `x` lies below the lower endpoint of `y`,
`robustlyGreater` in the opposite case, and `undetermined` otherwise. -/
@[expose] def threeWay : ThreeWay :=
  if x.upper k < y.lower k then .robustlyLess
  else if y.upper k < x.lower k then .robustlyGreater
  else .undetermined

/-- The comparison reports `robustlyLess` exactly when `x` lies robustly below `y`. -/
@[simp]
theorem threeWay_eq_robustlyLess_iff :
    x.threeWay y k = .robustlyLess ↔ x.Robust₂ y k (· < ·) := by
  rw [robust₂_lt_iff, threeWay]
  split_ifs <;> simp_all

/-- The comparison reports `robustlyGreater` exactly when `y` lies robustly below `x`. -/
@[simp]
theorem threeWay_eq_robustlyGreater_iff :
    x.threeWay y k = .robustlyGreater ↔ y.Robust₂ x k (· < ·) := by
  rw [robust₂_lt_iff, threeWay]
  split_ifs with h₁ h₂
  · simpa [robust₂_lt_iff] using x.robust₂_lt_asymm y k ((x.robust₂_lt_iff y k).2 h₁)
  · simpa using h₂
  · simpa using h₂

/-- The comparison is undetermined exactly when the two real intervals meet. -/
@[simp]
theorem threeWay_eq_undetermined_iff :
    x.threeWay y k = .undetermined ↔ (x.realInterval k ∩ y.realInterval k).Nonempty := by
  rw [nonempty_inter_realInterval_iff, threeWay]
  split_ifs with h₁ h₂ <;> simp only [false_iff, true_iff, not_and_or, not_le]
  · exact .inr h₁
  · exact .inl h₂
  · exact ⟨not_lt.1 h₂, not_lt.1 h₁⟩

/-- Exchanging the two quantities exchanges the two robust outcomes. -/
theorem threeWay_swap : y.threeWay x k = (x.threeWay y k).swap := by
  cases h : x.threeWay y k
  · rwa [ThreeWay.swap_robustlyLess, threeWay_eq_robustlyGreater_iff,
      ← threeWay_eq_robustlyLess_iff]
  · rwa [ThreeWay.swap_robustlyGreater, threeWay_eq_robustlyLess_iff,
      ← threeWay_eq_robustlyGreater_iff]
  · rw [ThreeWay.swap_undetermined, threeWay_eq_undetermined_iff, Set.inter_comm,
      ← threeWay_eq_undetermined_iff, h]

variable {x y k} in
/-- A robustly less outcome at a multiplier persists at every smaller multiplier. -/
theorem threeWay_eq_robustlyLess_of_le {k' : ℚ≥0} (hk : k ≤ k')
    (h : x.threeWay y k' = .robustlyLess) : x.threeWay y k = .robustlyLess := by
  rw [threeWay_eq_robustlyLess_iff] at h ⊢
  exact h.of_le hk

variable {x y k} in
/-- A robustly greater outcome at a multiplier persists at every smaller multiplier. -/
theorem threeWay_eq_robustlyGreater_of_le {k' : ℚ≥0} (hk : k ≤ k')
    (h : x.threeWay y k' = .robustlyGreater) : x.threeWay y k = .robustlyGreater := by
  rw [threeWay_eq_robustlyGreater_iff] at h ⊢
  exact h.of_le hk

/-- The two real intervals are disjoint exactly when one quantity lies robustly below the other.
Together with `robust₂_lt_asymm`, this says that robust order in either direction and a
nonempty intersection are exclusive and exhaustive. -/
theorem disjoint_realInterval_iff :
    Disjoint (x.realInterval k) (y.realInterval k) ↔
      x.Robust₂ y k (· < ·) ∨ y.Robust₂ x k (· < ·) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    ← threeWay_eq_undetermined_iff, ← threeWay_eq_robustlyLess_iff,
    ← threeWay_eq_robustlyGreater_iff]
  cases x.threeWay y k <;> simp

instance : Decidable (x.realInterval k ∩ y.realInterval k).Nonempty :=
  decidable_of_iff _ (x.threeWay_eq_undetermined_iff y k)

/-! ### Example: three-way comparison

A quantity `1.00 +0.10 -0.20` lies robustly below `1.20 +0.03 -0.05` at multiplier `1`, but at
multiplier `3` the two intervals meet and the order is undetermined. -/

example :
    (⟨1, 1 / 10, 1 / 5⟩ : Measured).threeWay ⟨6 / 5, 3 / 100, 1 / 20⟩ 1 = .robustlyLess := by
  decide +kernel

example :
    (⟨1, 1 / 10, 1 / 5⟩ : Measured).threeWay ⟨6 / 5, 3 / 100, 1 / 20⟩ 3 = .undetermined := by
  decide +kernel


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
    · have hle : t 0 * t 1 ≤ a := by simpa [Function.update_apply] using hp
      simpa [Function.update_apply] using hle.trans hab
  · intro i hi t ht a ha b hb hab hp
    have ht₀ : 0 ≤ t 0 := (by exact_mod_cast h₀ : (0 : ℝ) ≤ (m 0).lower k).trans
      (((m 0).mem_realInterval k).mp (ht 0)).1
    have ht₁ : 0 ≤ t 1 := (by exact_mod_cast h₁ : (0 : ℝ) ≤ (m 1).lower k).trans
      (((m 1).mem_realInterval k).mp (ht 1)).1
    fin_cases i
    · have hle : b * t 1 ≤ t 2 := by simpa [Function.update_apply] using hp
      simpa [Function.update_apply] using (mul_le_mul_of_nonneg_right hab ht₁).trans hle
    · have hle : t 0 * b ≤ t 2 := by simpa [Function.update_apply] using hp
      simpa [Function.update_apply] using (mul_le_mul_of_nonneg_left hab ht₀).trans hle
    · simp [increasing] at hi
  · simp [increasing, ← Rat.cast_mul]

end EpsilonEridani.Particles.Catalogue.Measured
