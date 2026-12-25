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
# Measured quantities and their intervals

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

## Main statements

* `Measured.interval_monotone`, `Measured.interval_zero`, `Measured.value_mem_interval`: the
  interval grows with the multiplier, is the point `{value}` at multiplier zero, and always contains
  the value; `Measured.midpoint_lower_upper_eq_value_iff`: at a positive multiplier the interval is
  centred on the value exactly when the two half-widths agree.
* `Measured.nonempty_inter_realInterval_iff`: endpoint comparisons characterize when two real
  intervals meet.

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

end EpsilonEridani.Particles.Catalogue

end
