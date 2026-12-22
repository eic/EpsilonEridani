/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Order.Interval.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measured quantities, their intervals, and robust comparisons

A tabulated measurement, as the *Review of Particle Physics* prints it, is a central value with an
upward and a downward uncertainty. This file holds such a quantity as exact data: the value is a
rational number and the two uncertainties are nonnegative rational *half-widths*, kept separate so
that an asymmetric error is never symmetrised. Following the convention that a quoted uncertainty
is a half-width, a measured quantity `x` together with a nonnegative *multiplier* `k` spans the
interval `[x.value - k * x.errMinus, x.value + k * x.errPlus]`. No
confidence level and no probability distribution is attached to that interval: the multiplier is
an explicit argument of every statement, and nothing here holds "within errors" without saying
which errors.

The multiplier and the half-widths are elements of `ℚ≥0`, so that their nonnegativity is part of
the type and no statement carries a side condition on them.

## Main definitions

* `Measured`: a central value with an upward and a downward half-width.
* `Measured.interval`: the interval spanned at multiplier `k`, as a `NonemptyInterval ℚ`;
  `Measured.realInterval` is the same interval as a set of real numbers.
* `Limit`: an upper limit, a lower limit or an allowed range. A limit has no central value and is
  not a measured quantity; the confidence level a source attaches to it is stored and not
  interpreted.
* `Measured.Robust₂`: the *robust* form of a relation between two measured quantities, which
  holds for every pair of real values in their intervals at multiplier `k`.
* `Measured.threeWay`: the three-way comparison of two measured quantities at multiplier `k`:
  robustly less, robustly greater, or undetermined.

## Main statements

* `Measured.interval_monotone`, `Measured.interval_zero`, `Measured.value_mem_interval`: the
  interval grows with the multiplier, is the point `{value}` at multiplier zero, and always contains
  the value; `Measured.midpoint_lower_upper_eq_value_iff`: at a positive multiplier the interval is
  centred on the value exactly when the two half-widths agree.
* `Measured.robust₂_iff_of_antitone_of_monotone`: a relation antitone in its first argument and
  monotone in its second holds robustly exactly when it holds at one corner, the upper endpoint
  of the first quantity and the lower endpoint of the second. In particular
  (`Measured.robust₂_lt_iff`, `Measured.robust₂_le_iff`) robust strict and weak order is a
  comparison of one upper endpoint with one lower endpoint.
* `Measured.threeWay_eq_robustlyLess_iff`, `Measured.threeWay_eq_robustlyGreater_iff`,
  `Measured.threeWay_eq_undetermined_iff`: the three outcomes of the comparison are exactly robust
  order in each direction and a nonempty intersection of the two real intervals. Consequently
  these three conditions are exclusive and exhaustive (`Measured.disjoint_realInterval_iff`,
  `Measured.robust₂_lt_asymm`), and each is decidable.

## References

* Particle Data Group, *Review of Particle Physics* (2026), Introduction: the treatment of errors
  and of limits.
* E. R. Cohen and B. N. Taylor, for the convention that a quoted uncertainty is a half-width.
-/

public section

namespace EpsilonEridani.Particles.Catalogue

/-- A measured quantity: a central value and two nonnegative uncertainty half-widths, in a unit
fixed by the context. The quantity spans `[value - k * errMinus, value + k * errPlus]` at
multiplier `k`; see `Measured.interval`. -/
@[ext]
structure Measured where
  /-- The central value. -/
  value : ℚ
  /-- The upward half-width. -/
  errPlus : ℚ≥0
  /-- The downward half-width, as a nonnegative number. -/
  errMinus : ℚ≥0
  deriving DecidableEq

namespace Measured

variable (x y : Measured) (k : ℚ≥0)

/-! ### The endpoints at a multiplier -/

/-- The lower endpoint `value - k * errMinus` at multiplier `k`. -/
@[expose] def lower : ℚ := x.value - k * x.errMinus

/-- The upper endpoint `value + k * errPlus` at multiplier `k`. -/
@[expose] def upper : ℚ := x.value + k * x.errPlus

theorem lower_def : x.lower k = x.value - k * x.errMinus := (rfl)

theorem upper_def : x.upper k = x.value + k * x.errPlus := (rfl)

@[simp]
theorem lower_zero : x.lower 0 = x.value := by simp [lower]

@[simp]
theorem upper_zero : x.upper 0 = x.value := by simp [upper]

@[simp, grind! .]
theorem lower_le_value : x.lower k ≤ x.value := by
  rw [lower_def]
  have : (0 : ℚ) ≤ k * x.errMinus := by positivity
  linarith

@[simp, grind! .]
theorem value_le_upper : x.value ≤ x.upper k := by
  rw [upper_def]
  have : (0 : ℚ) ≤ k * x.errPlus := by positivity
  linarith

@[simp, grind! .]
theorem lower_le_upper : x.lower k ≤ x.upper k :=
  (x.lower_le_value k).trans (x.value_le_upper k)

/-- The lower endpoint decreases as the multiplier grows. -/
theorem lower_antitone : Antitone x.lower := fun k k' h => by
  simp only [lower_def]
  have : (k : ℚ) * x.errMinus ≤ k' * x.errMinus :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) x.errMinus.cast_nonneg
  linarith

/-- The upper endpoint increases with the multiplier. -/
theorem upper_monotone : Monotone x.upper := fun k k' h => by
  simp only [upper_def]
  have : (k : ℚ) * x.errPlus ≤ k' * x.errPlus :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) x.errPlus.cast_nonneg
  linarith

/-- The midpoint of the interval at multiplier `k` lies `k * (errPlus - errMinus) / 2` above the
central value. -/
theorem midpoint_lower_upper :
    midpoint ℚ (x.lower k) (x.upper k) = x.value + k * (x.errPlus - x.errMinus) / 2 := by
  rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, lower_def, upper_def]
  ring

/-- At a positive multiplier the interval is centred on the central value exactly when the
quantity is symmetric, that is, when its two half-widths agree. -/
theorem midpoint_lower_upper_eq_value_iff (hk : 0 < k) :
    midpoint ℚ (x.lower k) (x.upper k) = x.value ↔ x.errPlus = x.errMinus := by
  rw [midpoint_lower_upper, ← NNRat.cast_inj (α := ℚ)]
  constructor
  · intro h
    have : (k : ℚ) * (x.errPlus - x.errMinus) = 0 := by linarith
    simpa [sub_eq_zero, hk.ne'] using this
  · intro h
    simp [h]

/-! ### The interval at a multiplier -/

/-- The interval `[value - k * errMinus, value + k * errPlus]` spanned at multiplier `k`, in
Mathlib's type of nonempty intervals. -/
def interval : NonemptyInterval ℚ := ⟨(x.lower k, x.upper k), x.lower_le_upper k⟩

@[simp]
theorem fst_interval : (x.interval k).fst = x.lower k := (rfl)

@[simp]
theorem snd_interval : (x.interval k).snd = x.upper k := (rfl)

/-- As a set, the rational interval at multiplier `k` is the closed interval between its lower and
upper endpoints. -/
@[simp]
theorem coe_interval : (x.interval k : Set ℚ) = Set.Icc (x.lower k) (x.upper k) := by
  rw [NonemptyInterval.coe_def, fst_interval, snd_interval]

/-- A rational number lies in the interval at multiplier `k` exactly when it lies between the lower
and upper endpoints. -/
@[simp]
theorem mem_interval {q : ℚ} : q ∈ x.interval k ↔ x.lower k ≤ q ∧ q ≤ x.upper k := by
  rw [NonemptyInterval.mem_def, fst_interval, snd_interval]

/-- The central value lies in the rational interval at every multiplier. -/
theorem value_mem_interval : x.value ∈ x.interval k :=
  (x.mem_interval k).2 ⟨x.lower_le_value k, x.value_le_upper k⟩

/-- The interval grows with the multiplier. -/
theorem interval_monotone : Monotone x.interval := fun _ _ h =>
  NonemptyInterval.le_def.2 ⟨x.lower_antitone h, x.upper_monotone h⟩

/-- At multiplier zero the interval is the single point of the central value. -/
@[simp]
theorem interval_zero : x.interval 0 = NonemptyInterval.pure x.value :=
  SetLike.coe_injective <| by
    rw [coe_interval, NonemptyInterval.coe_pure, lower_zero, upper_zero, Set.Icc_self]

/-- The interval at multiplier `k`, read as a set of real numbers. -/
def realInterval : Set ℝ := Set.Icc (x.lower k : ℝ) (x.upper k : ℝ)

theorem realInterval_def : x.realInterval k = Set.Icc (x.lower k : ℝ) (x.upper k : ℝ) := (rfl)

/-- A real number lies in the real interval at multiplier `k` exactly when it lies between the
lower and upper endpoints, cast to `ℝ`. -/
@[simp]
theorem mem_realInterval {t : ℝ} :
    t ∈ x.realInterval k ↔ (x.lower k : ℝ) ≤ t ∧ t ≤ x.upper k := (Iff.rfl)

/-- The rational points of the real interval are exactly the points of the rational interval. -/
@[simp]
theorem preimage_cast_realInterval :
    ((↑) : ℚ → ℝ) ⁻¹' x.realInterval k = x.interval k := by
  rw [realInterval_def, Rat.preimage_cast_Icc, coe_interval]

/-- The real interval is the rational endpoint interval mapped along the order embedding into `ℝ`.
This mapping extends the interval to all real numbers between its endpoints. -/
theorem realInterval_eq_coe_map : x.realInterval k =
    ((x.interval k).map (Rat.castOrderEmbedding (K := ℝ)).toOrderHom : Set ℝ) := by
  simp [realInterval_def, NonemptyInterval.coe_def, Rat.castOrderEmbedding]

/-- The central value lies in the real interval at every multiplier. -/
theorem value_mem_realInterval : (x.value : ℝ) ∈ x.realInterval k :=
  ⟨by exact_mod_cast x.lower_le_value k, by exact_mod_cast x.value_le_upper k⟩

/-- The lower endpoint lies in the real interval at every multiplier. -/
theorem lower_mem_realInterval : (x.lower k : ℝ) ∈ x.realInterval k :=
  ⟨le_rfl, by exact_mod_cast x.lower_le_upper k⟩

/-- The upper endpoint lies in the real interval at every multiplier. -/
theorem upper_mem_realInterval : (x.upper k : ℝ) ∈ x.realInterval k :=
  ⟨by exact_mod_cast x.lower_le_upper k, le_rfl⟩

@[simp]
theorem realInterval_nonempty : (x.realInterval k).Nonempty :=
  ⟨_, x.value_mem_realInterval k⟩

/-- The real interval grows with the multiplier. -/
theorem realInterval_monotone : Monotone x.realInterval := fun _ _ h =>
  Set.Icc_subset_Icc (by exact_mod_cast x.lower_antitone h) (by exact_mod_cast x.upper_monotone h)

/-- At multiplier zero the real interval is the single point of the central value. -/
@[simp]
theorem realInterval_zero : x.realInterval 0 = {(x.value : ℝ)} := by
  simp [realInterval_def]

/-! ### Robust statements and the three-way comparison -/

/-- The robust form at multiplier `k` of a relation `P` between two measured quantities: `P s t`
holds for every real `s` in the interval of `x` and every real `t` in the interval of `y`. -/
def Robust₂ (P : ℝ → ℝ → Prop) : Prop :=
  ∀ s ∈ x.realInterval k, ∀ t ∈ y.realInterval k, P s t

/-- The robust form of an arbitrary relation, unfolded. -/
theorem robust₂_def (P : ℝ → ℝ → Prop) :
    x.Robust₂ y k P ↔ ∀ s ∈ x.realInterval k, ∀ t ∈ y.realInterval k, P s t := (Iff.rfl)

variable {x y k} in
/-- A robust statement at a multiplier still holds at every smaller multiplier. -/
theorem Robust₂.of_le {P : ℝ → ℝ → Prop} {k' : ℚ≥0} (hk : k ≤ k') (h : x.Robust₂ y k' P) :
    x.Robust₂ y k P := fun s hs t ht =>
  h s (x.realInterval_monotone hk hs) t (y.realInterval_monotone hk ht)

/-- The corner reduction for two quantities: a relation antitone in its first argument and
monotone in its second holds robustly exactly when it holds at the upper endpoint of `x` and the
lower endpoint of `y`. -/
theorem robust₂_iff_of_antitone_of_monotone {P : ℝ → ℝ → Prop} (hP₁ : ∀ t, Antitone (P · t))
    (hP₂ : ∀ s, Monotone (P s)) : x.Robust₂ y k P ↔ P (x.upper k) (y.lower k) :=
  ⟨fun h => h _ (x.upper_mem_realInterval k) _ (y.lower_mem_realInterval k),
    fun h _ hs _ ht => hP₁ _ hs.2 (hP₂ _ ht.1 h)⟩

/-- Robust strict order is a comparison of endpoints: every value allowed for `x` lies below every
value allowed for `y` exactly when the upper endpoint of `x` lies below the lower endpoint of
`y`. -/
@[simp]
theorem robust₂_lt_iff : x.Robust₂ y k (· < ·) ↔ x.upper k < y.lower k :=
  (x.robust₂_iff_of_antitone_of_monotone y k (P := (· < ·)) (fun _ _ _ hs h => hs.trans_lt h)
    (fun _ _ _ ht h => h.trans_le ht)).trans Rat.cast_lt

/-- Robust weak order is a comparison of endpoints. -/
@[simp]
theorem robust₂_le_iff : x.Robust₂ y k (· ≤ ·) ↔ x.upper k ≤ y.lower k :=
  (x.robust₂_iff_of_antitone_of_monotone y k (P := (· ≤ ·)) (fun _ _ _ hs h => hs.trans h)
    (fun _ _ _ ht h => h.trans ht)).trans Rat.cast_le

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

/-- The two real intervals meet exactly when neither upper endpoint lies below the other lower
endpoint. -/
theorem nonempty_inter_realInterval_iff :
    (x.realInterval k ∩ y.realInterval k).Nonempty ↔
      x.lower k ≤ y.upper k ∧ y.lower k ≤ x.upper k := by
  have hx := x.lower_le_upper k
  have hy := y.lower_le_upper k
  rw [realInterval_def, realInterval_def, Set.Icc_inter_Icc, Set.nonempty_Icc]
  simp only [le_inf_iff, sup_le_iff, Rat.cast_le]
  tauto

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

end Measured

/-! ### Limits -/

/-- A limit, the form in which a source quotes a quantity it has bounded but not measured: an
upper limit, a lower limit, or an allowed range. A limit has no central value and is not a
`Measured` quantity. The confidence level a source attaches to it, as a fraction (`9 / 10` for a
90% confidence level), is stored as data and given no interpretation. -/
inductive Limit where
  /-- The quantity is at most `bound`. -/
  | upper (bound : ℚ) (confidence : Option ℚ)
  /-- The quantity is at least `bound`. -/
  | lower (bound : ℚ) (confidence : Option ℚ)
  /-- The quantity lies between `lo` and `hi`. -/
  | range (lo hi : ℚ) (le : lo ≤ hi) (confidence : Option ℚ)
  deriving DecidableEq

namespace Limit

/-- The set of real values a limit allows. -/
def toSet : Limit → Set ℝ
  | upper b _ => Set.Iic (b : ℝ)
  | lower b _ => Set.Ici (b : ℝ)
  | range lo hi _ _ => Set.Icc (lo : ℝ) (hi : ℝ)

@[simp]
theorem toSet_upper (b : ℚ) (c : Option ℚ) : (upper b c).toSet = Set.Iic (b : ℝ) := (rfl)

@[simp]
theorem toSet_lower (b : ℚ) (c : Option ℚ) : (lower b c).toSet = Set.Ici (b : ℝ) := (rfl)

@[simp]
theorem toSet_range (lo hi : ℚ) (h : lo ≤ hi) (c : Option ℚ) :
    (range lo hi h c).toSet = Set.Icc (lo : ℝ) (hi : ℝ) := (rfl)

/-- The confidence level a source attaches to a limit, if any. -/
def confidence : Limit → Option ℚ
  | upper _ c => c
  | lower _ c => c
  | range _ _ _ c => c

@[simp]
theorem confidence_upper (b : ℚ) (c : Option ℚ) : (upper b c).confidence = c := (rfl)

@[simp]
theorem confidence_lower (b : ℚ) (c : Option ℚ) : (lower b c).confidence = c := (rfl)

@[simp]
theorem confidence_range (lo hi : ℚ) (h : lo ≤ hi) (c : Option ℚ) :
    (range lo hi h c).confidence = c := (rfl)

/-- Every limit allows some value. -/
@[simp]
theorem toSet_nonempty : ∀ l : Limit, l.toSet.Nonempty
  | upper _ _ => Set.nonempty_Iic
  | lower _ _ => Set.nonempty_Ici
  | range _ _ h _ => Set.nonempty_Icc.2 (by exact_mod_cast h)

end Limit

/-! ### Examples

A quantity `1.00 +0.10 -0.20` lies robustly below `1.20 +0.03 -0.05` at multiplier `1`, but at
multiplier `3` the two intervals meet and the order is undetermined. -/

example :
    (⟨1, 1 / 10, 1 / 5⟩ : Measured).threeWay ⟨6 / 5, 3 / 100, 1 / 20⟩ 1 = .robustlyLess := by
  decide +kernel

example :
    (⟨1, 1 / 10, 1 / 5⟩ : Measured).threeWay ⟨6 / 5, 3 / 100, 1 / 20⟩ 3 = .undetermined := by
  decide +kernel

end EpsilonEridani.Particles.Catalogue

end
