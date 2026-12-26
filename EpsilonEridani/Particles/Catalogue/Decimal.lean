/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.Setoid.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Decimal numbers as a source prints them

A table of measured numbers is printed in decimal notation, and the printed form carries more
than its value: `1.50` and `1.5` are the same rational number but not the same entry of a table,
and a reader of the table needs both. This file separates the two. A `Decimal` is the printed
form, an integer mantissa and an integer decimal exponent; its value `Decimal.toRat` is the
rational number `mantissa * 10 ^ exponent`. Two decimals are equal as terms exactly when they
print the same way, and equivalent (`≈`) exactly when they have the same value.

A decimal literal written in Lean source elaborates to the decimal that prints it, digit for
digit: `(1.50 : Decimal)` has mantissa `150` and exponent `-2`, while `(1.5 : Decimal)` has
mantissa `15` and exponent `-1`.

## Main definitions

* `Decimal`: an integer mantissa and an integer decimal exponent.
* `Decimal.toRat`: the value `mantissa * 10 ^ exponent`.
* The `Setoid` instance on `Decimal` is the kernel of `Decimal.toRat`; it is decidable.
* `Decimal.appendZeros`: the same value printed with `n` more trailing zeros.
* `Decimal.IsCanonical`: the mantissa has no trailing zero, and zero is printed `0e0`.
* `Decimal.canonical`: the canonical decimal with the same value, obtained by dividing out the
  largest power of ten that divides the mantissa.
* The product of two decimals multiplies the mantissas and adds the exponents; the sum aligns
  both to the smaller exponent and adds the mantissas.

## Main statements

* `Decimal.range_toRat`: the values of decimals are exactly the rational numbers whose
  denominator divides a power of ten.
* `Decimal.toRat_mul`, `Decimal.toRat_add`: the value map is multiplicative and additive;
  `Decimal.mk_add_mk_same_exponent`: on aligned exponents the sum is the sum of the mantissas.
* `Decimal.IsCanonical.eq_of_toRat_eq` and `Decimal.existsUnique_isCanonical`: every value is
  the value of exactly one canonical decimal; `Decimal.canonical_eq_canonical_iff`: two decimals
  are equivalent exactly when their canonical forms coincide.
* `Decimal.appendZeros_canonical`: a decimal with a nonzero mantissa is its canonical form with
  trailing zeros appended.

## Implementation notes

`Decimal.canonical` divides out the trailing zeros with Mathlib's `padicValNat`, whose
implementation `Nat.maxPowDvdDiv` reduces in the kernel. Equivalence, canonicity and canonical
forms of concrete decimals are therefore decided by `decide +kernel`.

## References

* Particle Data Group, *Review of Particle Physics* (2026), Introduction: tabulated values are
  quoted as printed decimal numbers.
-/

public section

namespace EpsilonEridani.Particles.Catalogue

/-- A decimal number as a source prints it: an integer mantissa and an integer decimal exponent,
standing for `mantissa * 10 ^ exponent`. Two decimals with different printed forms are different
terms, even when they have the same value. -/
@[ext]
structure Decimal where
  /-- The digits, with their sign. -/
  mantissa : ℤ
  /-- The power of ten multiplying the mantissa. -/
  exponent : ℤ
deriving Repr

-- Expose the decision procedure so that importing modules can decide concrete equalities.
@[expose] section

deriving instance DecidableEq for Decimal

end

namespace Decimal

/-! ### The value map -/

/-- The value `mantissa * 10 ^ exponent` of a decimal. -/
@[expose] def toRat (d : Decimal) : ℚ := d.mantissa * (10 : ℚ) ^ d.exponent

@[simp]
theorem toRat_mk (m e : ℤ) : (⟨m, e⟩ : Decimal).toRat = m * (10 : ℚ) ^ e := rfl

@[simp]
theorem toRat_eq_zero_iff {d : Decimal} : d.toRat = 0 ↔ d.mantissa = 0 := by
  simp [toRat, zpow_ne_zero _ (by norm_num : (10 : ℚ) ≠ 0)]

/-- A decimal has nonnegative value exactly when its mantissa is nonnegative. -/
@[simp]
theorem toRat_nonneg_iff {d : Decimal} : 0 ≤ d.toRat ↔ 0 ≤ d.mantissa := by
  rw [toRat, mul_nonneg_iff_of_pos_right (zpow_pos (by norm_num) _), Int.cast_nonneg_iff]

/-- Two decimals are equivalent when they have the same value: the equivalence relation on
decimals is the kernel of `Decimal.toRat`. -/
instance : Setoid Decimal := Setoid.ker toRat

/-- Two decimals are equivalent exactly when they have the same value. -/
theorem equiv_iff {d e : Decimal} : d ≈ e ↔ d.toRat = e.toRat := Setoid.ker_def

instance : DecidableRel (α := Decimal) (· ≈ ·) := fun _ _ => decidable_of_iff _ equiv_iff.symm

/-- The values of decimals are exactly the rational numbers whose denominator divides a power of
ten. -/
theorem range_toRat : Set.range toRat = {q : ℚ | ∃ n : ℕ, q.den ∣ 10 ^ n} := by
  ext q
  constructor
  · rintro ⟨⟨m, e⟩, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
    · refine ⟨0, ?_⟩
      have : (m : ℚ) * 10 ^ (n : ℤ) = ((m * 10 ^ n : ℤ) : ℚ) := by push_cast; rw [zpow_natCast]
      rw [toRat_mk, this, Rat.den_intCast]
      exact one_dvd _
    · refine ⟨n, ?_⟩
      have h := Rat.den_dvd m (10 ^ n)
      rw [Rat.divInt_eq_div] at h
      have : (m : ℚ) * 10 ^ (-(n : ℤ)) = (m : ℚ) / ((10 ^ n : ℤ) : ℚ) := by
        push_cast; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
      rw [toRat_mk, this]
      exact_mod_cast h
  · rintro ⟨n, c, hc⟩
    have hc0 : (c : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hc ▸ pow_ne_zero n (by norm_num)))
    refine ⟨⟨q.num * c, -n⟩, ?_⟩
    have hc' : (10 : ℚ) ^ n = q.den * c := by exact_mod_cast hc
    rw [toRat_mk, Int.cast_mul, Int.cast_natCast, zpow_neg, zpow_natCast, hc', ← div_eq_mul_inv,
      mul_div_mul_right _ _ hc0, Rat.num_div_den]

/-! ### Trailing zeros -/

/-- The same value printed with `n` more trailing zeros: the mantissa gains `n` zero digits and
the exponent drops by `n`. -/
def appendZeros (d : Decimal) (n : ℕ) : Decimal := ⟨d.mantissa * 10 ^ n, d.exponent - n⟩

@[simp]
theorem mantissa_appendZeros (d : Decimal) (n : ℕ) :
    (d.appendZeros n).mantissa = d.mantissa * 10 ^ n := (rfl)

@[simp]
theorem exponent_appendZeros (d : Decimal) (n : ℕ) :
    (d.appendZeros n).exponent = d.exponent - n := (rfl)

@[simp]
theorem toRat_appendZeros (d : Decimal) (n : ℕ) : (d.appendZeros n).toRat = d.toRat := by
  simp only [toRat, mantissa_appendZeros, exponent_appendZeros]
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  push_cast
  field_simp

theorem appendZeros_equiv (d : Decimal) (n : ℕ) : d.appendZeros n ≈ d :=
  equiv_iff.2 (toRat_appendZeros d n)

/-- Padding the mantissa of `d` with zeros down to an exponent `x ≤ d.exponent` keeps the
value. -/
private theorem mantissa_mul_pow_mul_zpow {d : Decimal} {x : ℤ} (h : x ≤ d.exponent) :
    ((d.mantissa * 10 ^ (d.exponent - x).toNat : ℤ) : ℚ) * 10 ^ x = d.toRat := by
  conv_rhs => rw [← toRat_appendZeros d (d.exponent - x).toNat]
  rw [toRat, mantissa_appendZeros, exponent_appendZeros, Int.toNat_of_nonneg (by omega),
    sub_sub_cancel]

/-! ### Arithmetic -/

/-- The product of two decimals multiplies the mantissas and adds the exponents. -/
instance : Mul Decimal := ⟨fun d e => ⟨d.mantissa * e.mantissa, d.exponent + e.exponent⟩⟩

@[simp]
theorem mantissa_mul (d e : Decimal) : (d * e).mantissa = d.mantissa * e.mantissa := rfl

@[simp]
theorem exponent_mul (d e : Decimal) : (d * e).exponent = d.exponent + e.exponent := rfl

/-- The value of a product of decimals is the product of their values. -/
@[simp]
theorem toRat_mul (d e : Decimal) : (d * e).toRat = d.toRat * e.toRat := by
  simp only [toRat, mantissa_mul, exponent_mul]
  rw [zpow_add₀ (by norm_num)]
  push_cast
  ring

/-- The sum of two decimals: both are padded with trailing zeros down to the smaller exponent,
and the mantissas are added. -/
instance : Add Decimal :=
  ⟨fun d e =>
    ⟨d.mantissa * 10 ^ (d.exponent - min d.exponent e.exponent).toNat +
      e.mantissa * 10 ^ (e.exponent - min d.exponent e.exponent).toNat,
      min d.exponent e.exponent⟩⟩

@[simp]
theorem mantissa_add (d e : Decimal) :
    (d + e).mantissa = d.mantissa * 10 ^ (d.exponent - min d.exponent e.exponent).toNat +
      e.mantissa * 10 ^ (e.exponent - min d.exponent e.exponent).toNat := rfl

@[simp]
theorem exponent_add (d e : Decimal) : (d + e).exponent = min d.exponent e.exponent := rfl

/-- On aligned exponents the sum of two decimals is the sum of their mantissas. -/
@[simp]
theorem mk_add_mk_same_exponent (m n x : ℤ) : (⟨m, x⟩ + ⟨n, x⟩ : Decimal) = ⟨m + n, x⟩ := by
  ext <;> simp

/-- The value of a sum of decimals is the sum of their values. -/
@[simp]
theorem toRat_add (d e : Decimal) : (d + e).toRat = d.toRat + e.toRat := by
  rw [toRat, mantissa_add, exponent_add, Int.cast_add, add_mul,
    mantissa_mul_pow_mul_zpow (min_le_left _ _), mantissa_mul_pow_mul_zpow (min_le_right _ _)]

/-- The negative of a decimal negates the mantissa. -/
instance : Neg Decimal := ⟨fun d => ⟨-d.mantissa, d.exponent⟩⟩

@[simp]
theorem mantissa_neg (d : Decimal) : (-d).mantissa = -d.mantissa := rfl

@[simp]
theorem exponent_neg (d : Decimal) : (-d).exponent = d.exponent := rfl

@[simp]
theorem toRat_neg (d : Decimal) : (-d).toRat = -d.toRat := by
  simp [toRat]

/-- A decimal with a nonnegative mantissa is the decimal with the absolute value of its mantissa
and the same exponent. -/
theorem mk_natAbs_of_nonneg {d : Decimal} (h : 0 ≤ d.mantissa) :
    (⟨d.mantissa.natAbs, d.exponent⟩ : Decimal) = d :=
  Decimal.ext (Int.natAbs_of_nonneg h) rfl

/-- A decimal with a negative mantissa is the negative of the decimal with the absolute value of
its mantissa and the same exponent. -/
theorem neg_mk_natAbs_of_neg {d : Decimal} (h : d.mantissa < 0) :
    -(⟨d.mantissa.natAbs, d.exponent⟩ : Decimal) = d :=
  Decimal.ext (by rw [mantissa_neg]; dsimp only; omega) rfl

/-! ### Decimal literals -/

/-- A decimal literal elaborates to the decimal that prints it: `1.50` is the mantissa `150`
with exponent `-2`, and `15e3` is the mantissa `15` with exponent `3`. -/
instance : OfScientific Decimal where
  ofScientific m s e := ⟨m, if s then -(e : ℤ) else e⟩

@[simp]
theorem mantissa_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : Decimal).mantissa = m := rfl

@[simp]
theorem exponent_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : Decimal).exponent = if s then -(e : ℤ) else e := rfl

/-- The value of a decimal literal is the rational number the same literal denotes. -/
@[simp]
theorem toRat_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : Decimal).toRat = (OfScientific.ofScientific m s e : ℚ) := by
  rw [Rat.ofScientific_def']
  simp [toRat]

/-- An integer literal elaborates to the decimal that prints it: `15000` is the mantissa `15000`
with exponent `0`. -/
instance (n : ℕ) : OfNat Decimal n := ⟨⟨n, 0⟩⟩

@[simp]
theorem mantissa_ofNat (n : ℕ) : (ofNat(n) : Decimal).mantissa = n := rfl

@[simp]
theorem exponent_ofNat (n : ℕ) : (ofNat(n) : Decimal).exponent = 0 := rfl

/-- The value of an integer literal is the natural number it denotes. -/
@[simp]
theorem toRat_ofNat (n : ℕ) : (ofNat(n) : Decimal).toRat = n := by
  simp [toRat]

/-! ### The canonical form -/

/-- A decimal is canonical when its mantissa has no trailing zero, zero being written `0e0`. -/
def IsCanonical (d : Decimal) : Prop :=
  (d.mantissa = 0 → d.exponent = 0) ∧ (d.mantissa ≠ 0 → ¬ (10 : ℤ) ∣ d.mantissa)

theorem isCanonical_iff {d : Decimal} :
    d.IsCanonical ↔
      (d.mantissa = 0 → d.exponent = 0) ∧ (d.mantissa ≠ 0 → ¬ (10 : ℤ) ∣ d.mantissa) :=
  Iff.rfl

instance : DecidablePred IsCanonical := fun d =>
  inferInstanceAs (Decidable ((d.mantissa = 0 → d.exponent = 0) ∧
    (d.mantissa ≠ 0 → ¬ (10 : ℤ) ∣ d.mantissa)))

/-- Two canonical decimals with the same value are equal. -/
theorem IsCanonical.eq_of_toRat_eq {c d : Decimal} (hc : c.IsCanonical) (hd : d.IsCanonical)
    (h : c.toRat = d.toRat) : c = d := by
  wlog hle : c.exponent ≤ d.exponent generalizing c d
  · exact (this hd hc h.symm (le_of_not_ge hle)).symm
  by_cases hc0 : c.mantissa = 0
  · have hd0 : d.mantissa = 0 := toRat_eq_zero_iff.1 (h ▸ toRat_eq_zero_iff.2 hc0)
    ext
    · rw [hc0, hd0]
    · rw [hc.1 hc0, hd.1 hd0]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, d.exponent = c.exponent + n :=
      ⟨(d.exponent - c.exponent).toNat, by omega⟩
    have hm : c.mantissa = d.mantissa * 10 ^ n := by
      have h10 : (10 : ℚ) ^ c.exponent ≠ 0 := zpow_ne_zero _ (by norm_num)
      rw [toRat, toRat, hn, zpow_add₀ (by norm_num), zpow_natCast, mul_comm (10 ^ c.exponent : ℚ),
        ← mul_assoc] at h
      exact_mod_cast mul_right_cancel₀ h10 h
    cases n with
    | zero => ext <;> simp_all
    | succ n =>
      refine absurd ?_ (hc.2 hc0)
      rw [hm, pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _

/-- The canonical decimal with the same value as `d`: the largest power of ten dividing the
mantissa is moved into the exponent, and zero is sent to `0e0`. -/
@[expose]
def canonical (d : Decimal) : Decimal :=
  if d.mantissa = 0 then ⟨0, 0⟩
  else ⟨d.mantissa / 10 ^ padicValNat 10 d.mantissa.natAbs,
    d.exponent + padicValNat 10 d.mantissa.natAbs⟩

/-- A decimal with a nonzero mantissa is its canonical form with trailing zeros appended: the
printed forms of a nonzero value differ only in their number of trailing zeros. -/
theorem appendZeros_canonical {d : Decimal} (h0 : d.mantissa ≠ 0) :
    d.canonical.appendZeros (padicValNat 10 d.mantissa.natAbs) = d := by
  have hdvd : (10 : ℤ) ^ padicValNat 10 d.mantissa.natAbs ∣ d.mantissa := by
    have : ((10 ^ padicValNat 10 d.mantissa.natAbs : ℕ) : ℤ) ∣ d.mantissa :=
      Int.ofNat_dvd_left.2 (Dvd.intro_left _ (Nat.divMaxPow_mul_pow_padicValNat 10 _))
    exact_mod_cast this
  ext
  · simp [canonical, h0, Int.ediv_mul_cancel hdvd]
  · simp [canonical, h0]

@[simp]
theorem isCanonical_canonical (d : Decimal) : d.canonical.IsCanonical := by
  by_cases h0 : d.mantissa = 0
  · simp [canonical, h0, IsCanonical]
  -- In absolute value, the canonical mantissa is `Nat.divMaxPow`, which `10` does not divide.
  have habs : d.canonical.mantissa.natAbs = d.mantissa.natAbs.divMaxPow 10 := by
    have h := congrArg (fun c : Decimal => c.mantissa.natAbs) (appendZeros_canonical h0)
    simp only [mantissa_appendZeros, Int.natAbs_mul, Int.natAbs_pow] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide))
      (h.trans (Nat.divMaxPow_mul_pow_padicValNat 10 _).symm)
  have hne : d.mantissa.natAbs.divMaxPow 10 ≠ 0 := by
    intro h
    have := Nat.divMaxPow_mul_pow_padicValNat 10 d.mantissa.natAbs
    rw [h, zero_mul] at this
    exact h0 (Int.natAbs_eq_zero.1 this.symm)
  refine ⟨fun h => absurd (by rw [← habs, h, Int.natAbs_zero]) hne, fun _ h10 => ?_⟩
  rw [← Int.natAbs_dvd_natAbs, habs] at h10
  exact Nat.not_dvd_divMaxPow (by norm_num) (by simpa using h0) h10

@[simp]
theorem toRat_canonical (d : Decimal) : d.canonical.toRat = d.toRat := by
  by_cases h0 : d.mantissa = 0
  · simp [canonical, h0, toRat]
  · have h := congrArg toRat (appendZeros_canonical h0)
    rwa [toRat_appendZeros] at h

theorem canonical_equiv (d : Decimal) : d.canonical ≈ d := equiv_iff.2 (toRat_canonical d)

/-- Every value of a decimal is the value of exactly one canonical decimal. -/
theorem existsUnique_isCanonical (d : Decimal) :
    ∃! c : Decimal, c.IsCanonical ∧ c.toRat = d.toRat :=
  ⟨d.canonical, ⟨isCanonical_canonical d, toRat_canonical d⟩, fun _ ⟨hc, h⟩ =>
    hc.eq_of_toRat_eq (isCanonical_canonical d) (h.trans (toRat_canonical d).symm)⟩

/-- Two decimals have the same value exactly when they have the same canonical form. -/
@[simp]
theorem canonical_eq_canonical_iff {d e : Decimal} : d.canonical = e.canonical ↔ d ≈ e := by
  rw [equiv_iff, ← toRat_canonical d, ← toRat_canonical e]
  exact ⟨congrArg toRat, (isCanonical_canonical d).eq_of_toRat_eq (isCanonical_canonical e)⟩

@[simp]
theorem canonical_eq_self_iff {d : Decimal} : d.canonical = d ↔ d.IsCanonical :=
  ⟨fun h => h ▸ isCanonical_canonical d,
    fun h => (isCanonical_canonical d).eq_of_toRat_eq h (toRat_canonical d)⟩

@[simp]
theorem canonical_appendZeros (d : Decimal) (n : ℕ) : (d.appendZeros n).canonical = d.canonical :=
  canonical_eq_canonical_iff.2 (appendZeros_equiv d n)

@[simp]
theorem canonical_canonical (d : Decimal) : d.canonical.canonical = d.canonical :=
  canonical_eq_self_iff.2 (isCanonical_canonical d)

/-! ### Examples -/

/-- `1.50` and `1.5` print differently and have the same value; their common canonical form is
`15e-1`. -/
example : (1.50 : Decimal) ≠ 1.5 ∧ (1.50 : Decimal) ≈ 1.5 ∧
    (1.50 : Decimal).canonical = ⟨15, -1⟩ ∧ (1.5 : Decimal).canonical = ⟨15, -1⟩ := by
  decide +kernel

example : (1.50 : Decimal) = ⟨150, -2⟩ ∧ (15e3 : Decimal) = ⟨15, 3⟩ ∧
    (15000 : Decimal) = ⟨15000, 0⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- `15000` and `15e3` print differently and have the same canonical form `15e3`. -/
example : (15000 : Decimal).canonical = (15e3 : Decimal) := by
  decide +kernel

end Decimal

end EpsilonEridani.Particles.Catalogue
