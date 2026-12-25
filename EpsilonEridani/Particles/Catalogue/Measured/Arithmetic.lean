/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Measured.Robust
public import TauCeti.Algebra.Order.Interval.CornerHull
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of measured quantities

Independent sums and differences of measurements have intervals whose endpoints are affine
in the common uncertainty multiplier. In particular, a two-body threshold is itself a
measured quantity, and robust comparisons against a sum can be computed using rational
endpoints. Products, quotients and squares are evaluated at a specified multiplier using
exact interval ranges. Their endpoints can be computed in `ℚ` and then cast to `ℝ`.

The set operations describe independent choices in the operand intervals. The dependency
problem of interval arithmetic (Moore, Kearfott and Cloud, *Introduction to Interval Analysis*,
SIAM, 2009) arises when an expression uses the same uncertain quantity more than once:
the range of `t - t` can be strictly smaller than the difference of the two operand intervals.

The interval sum and difference use Mathlib's pointwise interval arithmetic. The product and
quotient use TauCeti's `NonemptyInterval.coe_cornerHull_mul` and
`NonemptyInterval.coe_cornerHull_div`, which give the exact ranges from corner values.
-/

public section

open scoped Pointwise BigOperators
open Set

namespace EpsilonEridani.Particles.Catalogue.Measured

/-- The sum adds the central values and the corresponding uncertainty half-widths. -/
instance : Add Measured := ⟨fun x y => ⟨x.value + y.value, x.errPlus + y.errPlus,
  x.errMinus + y.errMinus⟩⟩

/-- The exactly known zero quantity. -/
instance : Zero Measured := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem value_add (x y : Measured) : (x + y).value = x.value + y.value := (rfl)
@[simp] theorem errPlus_add (x y : Measured) : (x + y).errPlus = x.errPlus + y.errPlus := (rfl)
@[simp] theorem errMinus_add (x y : Measured) : (x + y).errMinus = x.errMinus + y.errMinus := (rfl)
@[simp] theorem value_zero : (0 : Measured).value = 0 := (rfl)
@[simp] theorem errPlus_zero : (0 : Measured).errPlus = 0 := (rfl)
@[simp] theorem errMinus_zero : (0 : Measured).errMinus = 0 := (rfl)

/-- Componentwise addition and exact zero form an additive commutative monoid, enabling finite
sums and natural scalar multiplication of measurements with independently added half-widths. -/
instance : AddCommMonoid Measured where
  add_assoc x y z := by ext <;> simp [add_assoc]
  add_comm x y := by ext <;> simp [add_comm]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec

/-- Independent subtraction adds the opposite half-widths of the second measurement. -/
instance : Sub Measured := ⟨fun x y => ⟨x.value - y.value, x.errPlus + y.errMinus,
  x.errMinus + y.errPlus⟩⟩

@[simp] theorem value_sub (x y : Measured) : (x - y).value = x.value - y.value := (rfl)
@[simp] theorem errPlus_sub (x y : Measured) : (x - y).errPlus = x.errPlus + y.errMinus := (rfl)
@[simp] theorem errMinus_sub (x y : Measured) : (x - y).errMinus = x.errMinus + y.errPlus := (rfl)

variable (x y : Measured) (k : ℚ≥0)

@[simp] theorem lower_add : (x + y).lower k = x.lower k + y.lower k := by
  simp [lower_def, mul_add]
  ring

@[simp] theorem upper_add : (x + y).upper k = x.upper k + y.upper k := by
  simp [upper_def, mul_add]
  ring

@[simp] theorem lower_zero_quantity : (0 : Measured).lower k = 0 := by simp [lower_def]
@[simp] theorem upper_zero_quantity : (0 : Measured).upper k = 0 := by simp [upper_def]

@[simp] theorem lower_sub : (x - y).lower k = x.lower k - y.upper k := by
  simp [lower_def, upper_def, mul_add]
  ring

@[simp] theorem upper_sub : (x - y).upper k = x.upper k - y.lower k := by
  simp [lower_def, upper_def, mul_add]
  ring

/-- The rational interval of a sum at a common multiplier is the interval sum. -/
@[simp] theorem interval_add : (x + y).interval k = x.interval k + y.interval k := by
  ext <;> simp

/-- The rational interval of an independent difference at a common multiplier is the interval
difference. -/
@[simp] theorem interval_sub : (x - y).interval k = x.interval k - y.interval k := by
  ext <;> simp

@[simp] theorem interval_zero_quantity : (0 : Measured).interval k = 0 := by
  ext <;> simp

/-- Every point of the real interval of a sum is a sum of independent allowed values, and vice
versa. -/
@[simp] theorem realInterval_add :
    (x + y).realInterval k = x.realInterval k + y.realInterval k := by
  simp only [realInterval_def, lower_add, upper_add, Rat.cast_add]
  exact (Set.Icc_add_Icc (by exact_mod_cast x.lower_le_upper k)
    (by exact_mod_cast y.lower_le_upper k)).symm

/-- The real interval of an independent difference is exactly the set of differences. -/
@[simp] theorem realInterval_sub :
    (x - y).realInterval k = x.realInterval k - y.realInterval k := by
  simp only [realInterval_def, lower_sub, upper_sub, Rat.cast_sub]
  exact (Set.Icc_sub_Icc (by exact_mod_cast x.lower_le_upper k)
    (by exact_mod_cast y.lower_le_upper k)).symm

@[simp] theorem realInterval_zero_quantity : (0 : Measured).realInterval k = 0 := by
  simp [realInterval_def, ← Set.singleton_zero]

@[simp] theorem value_nsmul (n : ℕ) : (n • x).value = n • x.value := by
  induction n <;> simp_all only [zero_nsmul, succ_nsmul, value_zero, value_add]

@[simp] theorem errPlus_nsmul (n : ℕ) : (n • x).errPlus = n • x.errPlus := by
  induction n <;> simp_all only [zero_nsmul, succ_nsmul, errPlus_zero, errPlus_add]

@[simp] theorem errMinus_nsmul (n : ℕ) : (n • x).errMinus = n • x.errMinus := by
  induction n <;> simp_all only [zero_nsmul, succ_nsmul, errMinus_zero, errMinus_add]

@[simp] theorem lower_nsmul (n : ℕ) : (n • x).lower k = n • x.lower k := by
  induction n <;> simp_all only [zero_nsmul, succ_nsmul, lower_zero_quantity, lower_add]

@[simp] theorem upper_nsmul (n : ℕ) : (n • x).upper k = n • x.upper k := by
  induction n <;> simp_all only [zero_nsmul, succ_nsmul, upper_zero_quantity, upper_add]

/-- At a common multiplier, taking the rational interval commutes with natural scaling. -/
@[simp] theorem interval_nsmul (n : ℕ) : (n • x).interval k = n • x.interval k := by
  induction n <;> simp_all [succ_nsmul]

/-- Natural scaling of measurements gives the corresponding repeated pointwise interval sum. -/
@[simp] theorem realInterval_nsmul (n : ℕ) :
    (n • x).realInterval k = n • x.realInterval k := by
  induction n <;> simp_all [succ_nsmul]

section Sum

variable {ι : Type*} (s : Finset ι) (m : ι → Measured)

@[simp] theorem value_sum : (∑ i ∈ s, m i).value = ∑ i ∈ s, (m i).value := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

@[simp] theorem errPlus_sum : (∑ i ∈ s, m i).errPlus = ∑ i ∈ s, (m i).errPlus := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

@[simp] theorem errMinus_sum : (∑ i ∈ s, m i).errMinus = ∑ i ∈ s, (m i).errMinus := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

@[simp] theorem lower_sum : (∑ i ∈ s, m i).lower k = ∑ i ∈ s, (m i).lower k := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

@[simp] theorem upper_sum : (∑ i ∈ s, m i).upper k = ∑ i ∈ s, (m i).upper k := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

/-- At a common multiplier, taking the rational interval commutes with finite sums. -/
@[simp] theorem interval_sum : (∑ i ∈ s, m i).interval k = ∑ i ∈ s, (m i).interval k := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

/-- The exact set of sums over a finite family is the real interval of its measured sum. -/
@[simp] theorem realInterval_sum : (∑ i ∈ s, m i).realInterval k =
    ∑ i ∈ s, (m i).realInterval k := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

/-- Membership in the measured sum interval means that there is an assignment of independent
values in the summands' intervals attaining the given total. -/
theorem mem_realInterval_sum {t : ℝ} : t ∈ (∑ i ∈ s, m i).realInterval k ↔
    ∃ a : ι → ℝ, (∀ i ∈ s, a i ∈ (m i).realInterval k) ∧ ∑ i ∈ s, a i = t := by
  rw [realInterval_sum, Set.mem_finsetSum]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact ⟨a, fun _ hi => ha hi, heq⟩
  · rintro ⟨a, ha, heq⟩
    exact ⟨a, fun hi => ha _ hi, heq⟩

/-- Robust comparison with a measured sum is equivalent to comparison against every assignment
of allowed values to the summands. -/
theorem robust₂_sum_iff (P : ℝ → ℝ → Prop) : x.Robust₂ (∑ i ∈ s, m i) k P ↔
    ∀ t ∈ x.realInterval k, ∀ a : ι → ℝ, (∀ i ∈ s, a i ∈ (m i).realInterval k) →
      P t (∑ i ∈ s, a i) := by
  rw [robust₂_def]
  constructor
  · intro h t ht a ha
    exact h t ht _ ((mem_realInterval_sum k s m).2 ⟨a, ha, rfl⟩)
  · intro h t ht u hu
    obtain ⟨a, ha, rfl⟩ := (mem_realInterval_sum k s m).1 hu
    exact h t ht a ha

-- Rewrite the quantified order statements before `simp` expands interval membership.
/-- Strict robust order against a finite sum is decidable by comparing the upper endpoint of the
first quantity with the sum of the lower endpoints. -/
@[simp↓] theorem forall_lt_sum_iff :
    (∀ t ∈ x.realInterval k, ∀ a : ι → ℝ, (∀ i ∈ s, a i ∈ (m i).realInterval k) →
      t < ∑ i ∈ s, a i) ↔ x.upper k < ∑ i ∈ s, (m i).lower k := by
  rw [← robust₂_sum_iff, robust₂_lt_iff, lower_sum]

/-- Weak robust order against a finite sum is decidable by the corresponding endpoint
comparison. -/
@[simp↓] theorem forall_le_sum_iff :
    (∀ t ∈ x.realInterval k, ∀ a : ι → ℝ, (∀ i ∈ s, a i ∈ (m i).realInterval k) →
      t ≤ ∑ i ∈ s, a i) ↔ x.upper k ≤ ∑ i ∈ s, (m i).lower k := by
  rw [← robust₂_sum_iff, robust₂_le_iff, lower_sum]

end Sum

/-! ### Nonlinear operations at a fixed multiplier -/

/-- The exact product range is the real interval between the least and greatest of the four
rational endpoint products. -/
theorem realInterval_mul_realInterval : x.realInterval k * y.realInterval k =
    ((TauCeti.cornerHull (· * ·) (x.interval k) (y.interval k)).map
      (Rat.castOrderEmbedding (K := ℝ)).toOrderHom : Set ℝ) := by
  rw [realInterval_eq_coe_map, realInterval_eq_coe_map, ← Set.image2_mul,
    ← NonemptyInterval.coe_cornerHull_mul]
  simp [NonemptyInterval.coe_def, Rat.castOrderEmbedding]

/-- For nonnegative quantities the exact product range has endpoints given by the two lower and
the two upper endpoints, respectively. -/
theorem realInterval_mul_realInterval_of_nonneg (hx : 0 ≤ x.lower k) (hy : 0 ≤ y.lower k) :
    x.realInterval k * y.realInterval k =
      Icc (↑(x.lower k * y.lower k) : ℝ) ↑(x.upper k * y.upper k) := by
  have hxu := x.lower_le_upper k
  have hyu := y.lower_le_upper k
  have h₁ := mul_le_mul_of_nonneg_right hxu hy
  have h₂ := mul_le_mul_of_nonneg_left hyu hx
  have h₃ := mul_le_mul_of_nonneg_left hyu (hx.trans hxu)
  have h₄ := mul_le_mul_of_nonneg_right hxu (hy.trans hyu)
  rw [realInterval_mul_realInterval]
  simp [NonemptyInterval.coe_def, Rat.castOrderEmbedding, min_eq_left h₁, min_eq_right h₄,
    min_eq_left h₂, max_eq_right h₁, max_eq_left h₄, max_eq_right h₃]

/-- For a denominator interval avoiding zero, the exact quotient range is the real interval
between the least and greatest of the four rational endpoint quotients. -/
theorem realInterval_div_realInterval (hy : (0 : ℚ) ∉ y.interval k) :
    x.realInterval k / y.realInterval k =
      ((TauCeti.cornerHull (· / ·) (x.interval k) (y.interval k)).map
        (Rat.castOrderEmbedding (K := ℝ)).toOrderHom : Set ℝ) := by
  have hy' : (0 : ℝ) ∉ (y.interval k).map (Rat.castOrderEmbedding (K := ℝ)).toOrderHom := by
    simpa [NonemptyInterval.mem_def, Rat.castOrderEmbedding] using hy
  rw [realInterval_eq_coe_map, realInterval_eq_coe_map, ← Set.image2_div,
    ← NonemptyInterval.coe_cornerHull_div _ _ hy']
  simp [NonemptyInterval.coe_def, Rat.castOrderEmbedding]

/-- The square of a single allowed value has the exact interval range with maximum the larger
endpoint square and minimum the square of the distance from zero to the interval. This distance
is `max 0 (max lower (-upper))`. -/
theorem image_sq_realInterval : (fun t : ℝ => t ^ 2) '' x.realInterval k =
    Icc (↑((max 0 (max (x.lower k) (-x.upper k))) ^ 2) : ℝ)
      ↑(max (x.lower k ^ 2) (x.upper k ^ 2)) := by
  have hab : (x.lower k : ℝ) ≤ x.upper k := by exact_mod_cast x.lower_le_upper k
  have hcont : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
  have hp : MonotoneOn (fun t : ℝ => t ^ 2) (Ici 0) := pow_left_monotoneOn
  have hn : AntitoneOn (fun t : ℝ => t ^ 2) (Iic 0) := by
    intro a ha b hb hab
    exact sq_le_sq.mpr (by
      simpa only [abs_of_nonpos ha, abs_of_nonpos hb, neg_le_neg_iff] using hab)
  rw [realInterval_def]
  push_cast
  by_cases ha : 0 ≤ (x.lower k : ℝ)
  · have h := hp (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
    rw [hcont.continuousOn.image_Icc_of_monotoneOn hab (hp.mono fun _ ht => ha.trans ht.1)]
    rw [max_eq_left (by linarith : -(x.upper k : ℝ) ≤ x.lower k), max_eq_right h]
    simp [max_eq_right ha]
  · have ha' := le_of_not_ge ha
    by_cases hb : (x.upper k : ℝ) ≤ 0
    · have h := hn (Set.mem_Iic.mpr (hab.trans hb)) (Set.mem_Iic.mpr hb) hab
      rw [hcont.continuousOn.image_Icc_of_antitoneOn hab (hn.mono fun _ ht => ht.2.trans hb)]
      rw [max_eq_right (by linarith : (x.lower k : ℝ) ≤ -x.upper k), max_eq_left h]
      simp [max_eq_right (neg_nonneg.mpr hb)]
    · have hb' := le_of_not_ge hb
      rw [← Set.Icc_union_Icc_eq_Icc ha' hb', Set.image_union,
        hcont.continuousOn.image_Icc_of_antitoneOn ha' (hn.mono fun _ ht => ht.2),
        hcont.continuousOn.image_Icc_of_monotoneOn hb' (hp.mono fun _ ht => ht.1)]
      simp only [zero_pow (by decide : 2 ≠ 0)]
      rw [Set.Icc_union_Icc' (sq_nonneg _) (sq_nonneg _), min_self,
        max_eq_left (max_le ha' (neg_nonpos.mpr hb'))]
      norm_num

/-- The dependency problem: if a measurement has a nondegenerate interval, the range of the
expression `t - t` is a proper subset of the interval difference obtained by independent
choices of the two occurrences. -/
theorem image_sub_self_ssubset (h : x.lower k < x.upper k) :
    (fun t : ℝ => t - t) '' x.realInterval k ⊂ x.realInterval k - x.realInterval k := by
  have hlt : (x.lower k : ℝ) < x.upper k := by exact_mod_cast h
  have hzero : (fun t : ℝ => t - t) '' x.realInterval k = {0} := by
    simpa only [sub_self] using (x.realInterval_nonempty k).image_const (0 : ℝ)
  rw [hzero, Set.ssubset_iff_subset_ne]
  refine ⟨Set.singleton_subset_iff.mpr ?_, ?_⟩
  · exact sub_self (x.value : ℝ) ▸ Set.sub_mem_sub (x.value_mem_realInterval k)
      (x.value_mem_realInterval k)
  · intro heq
    have hm := Set.sub_mem_sub (x.upper_mem_realInterval k) (x.lower_mem_realInterval k)
    rw [← heq, Set.mem_singleton_iff] at hm
    linarith

-- A nominal threshold comparison can become undetermined once uncertainties are included.
example : let a : Measured := ⟨2, 1, 0⟩
    let b : Measured := ⟨1, 0, 1 / 2⟩
    let c : Measured := ⟨2, 0, 1 / 2⟩
    a.value < (b + c).value ∧ a.threeWay (b + c) 1 = .undetermined := by
  decide +kernel

example : (fun t : ℝ => t - t) '' (⟨1, 1, 1⟩ : Measured).realInterval 1 ⊂
    (⟨1, 1, 1⟩ : Measured).realInterval 1 - (⟨1, 1, 1⟩ : Measured).realInterval 1 :=
  image_sub_self_ssubset _ _ (by decide +kernel)

end EpsilonEridani.Particles.Catalogue.Measured
