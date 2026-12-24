/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Calculus.Polynomial
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# Legendre polynomials

The Legendre polynomials `Pₙ : ℝ[X]` are defined by Bonnet's three-term recurrence

  `P₀ = 1`, `P₁ = X`, `(n + 2) Pₙ₊₂ = (2n + 3) X Pₙ₊₁ - (n + 1) Pₙ`,

and this file develops their algebraic theory and their orthogonality on `[-1, 1]`. They are the
angular functions of the partial-wave expansion: a function of the angle between two directions
is expanded in `Pₙ (cos θ)`, and orthogonality is what makes the coefficients of that expansion
unique.

## Main definitions

* `EpsilonEridani.Polynomial.legendre n`: the Legendre polynomial `Pₙ`.
* `EpsilonEridani.Polynomial.legendreSequence`: the family as a `Polynomial.Sequence`.

## Main statements

* `legendre_add_two`, `add_two_mul_legendre_add_two`: the three-term recurrence, solved for
  `Pₙ₊₂` and in Bonnet's form;
* `natDegree_legendre`, `leadingCoeff_legendre`: `Pₙ` has degree `n` and leading coefficient
  `(2n choose n) / 2ⁿ`;
* `legendre_comp_neg_X`: the parity relation `Pₙ (-X) = (-1)ⁿ Pₙ`;
* `legendre_eval_one`, `legendre_eval_neg_one`: `Pₙ (1) = 1` and `Pₙ (-1) = (-1)ⁿ`;
* `shiftedLegendre_eval_eq_legendre_eval`: Mathlib's shifted polynomial satisfies
  `Pₙ* (x) = Pₙ (1 - 2x)`;
* `derivative_legendre_succ`, `X_mul_derivative_legendre_succ`,
  `one_sub_X_sq_mul_derivative_legendre_succ`: the ladder relations for the derivatives;
* `derivative_one_sub_X_sq_mul_derivative_legendre`: Legendre's differential equation
  `((1 - X²) Pₙ')' = -n (n + 1) Pₙ`;
* `one_sub_X_sq_mul_derivative_derivative_legendre`: the same equation in expanded form,
  `(1 - X²) Pₙ'' = 2 X Pₙ' - n (n + 1) Pₙ`;
* `add_two_smul_integral_legendre_add_two_smul`: Bonnet's recurrence integrated over `[-1, 1]`
  against a weight integrable on `[-1, 1]`, with values in a real normed space;
* `integral_legendre_mul_legendre`, `setIntegral_Icc_legendre_mul_legendre`: the orthogonality
  relation `∫₋₁¹ Pₘ Pₙ = if m = n then 2 / (2n + 1) else 0`, as an interval integral and as a set
  integral over `Set.Icc (-1) 1`;
* `setIntegral_Ioc_shiftedLegendre_mul_shiftedLegendre`: the shifted orthogonality relation
  `∫₀¹ Pₘ* Pₙ* = if m = n then 1 / (2n + 1) else 0`;
* `setIntegral_Ioc_eval_mul_shiftedLegendre_eq_zero`: `Pₙ*` is orthogonal on `(0, 1]` to every
  real polynomial of degree less than `n`.

Mathlib's `Polynomial.shiftedLegendre` is the integer-coefficient family on `[0, 1]` given by
explicit coefficients, with its Rodrigues formula. Its orthogonality on `(0, 1]`
(`setIntegral_Ioc_shiftedLegendre_mul_shiftedLegendre`) and orthogonality to lower degrees
follow from TauCeti's Legendre integral formulas by the substitution `x = (1 - t) / 2`.
The identification with `Pₙ (1 - 2x)` uses TauCeti's
`shiftedLegendre_eval₂_succ_succ` for Bonnet's recurrence in the shifted variable.

## References

* [M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, ch. 8 and 22]
* [NIST Digital Library of Mathematical Functions, §18.3, §18.8, §18.9](https://dlmf.nist.gov/18)
-/

@[expose] public section

namespace EpsilonEridani

namespace Polynomial

open _root_.Polynomial

/-- The **Legendre polynomial** `Pₙ`, defined by `P₀ = 1`, `P₁ = X` and Bonnet's recurrence
`(n + 2) Pₙ₊₂ = (2n + 3) X Pₙ₊₁ - (n + 1) Pₙ` (see `legendre_add_two` and
`add_two_mul_legendre_add_two`). -/
noncomputable def legendre : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C ((n + 2 : ℝ)⁻¹) *
      ((2 * n + 3 : ℝ[X]) * X * legendre (n + 1) - (n + 1 : ℝ[X]) * legendre n)

/-- `P₀ = 1`. -/
@[simp] theorem legendre_zero : legendre 0 = 1 := by rw [legendre]

/-- `P₁ = X`. -/
@[simp] theorem legendre_one : legendre 1 = X := by rw [legendre]

/-- The three-term recurrence solved for `Pₙ₊₂`:
`Pₙ₊₂ = ((2n + 3) X Pₙ₊₁ - (n + 1) Pₙ) / (n + 2)`. Use it by explicit rewriting; it is not a
`simp` lemma, since the expanded form is not a normal form. -/
theorem legendre_add_two (n : ℕ) : legendre (n + 2) = C ((n + 2 : ℝ)⁻¹) *
    ((2 * n + 3 : ℝ[X]) * X * legendre (n + 1) - (n + 1 : ℝ[X]) * legendre n) := by
  rw [legendre]

/-- **Bonnet's recurrence** `(n + 2) Pₙ₊₂ = (2n + 3) X Pₙ₊₁ - (n + 1) Pₙ`, the defining relation
of the Legendre polynomials. -/
theorem add_two_mul_legendre_add_two (n : ℕ) : (n + 2 : ℝ[X]) * legendre (n + 2) =
    (2 * n + 3 : ℝ[X]) * X * legendre (n + 1) - (n + 1 : ℝ[X]) * legendre n := by
  have hcoeff : (n + 2 : ℝ[X]) = C (n + 2 : ℝ) := by
    rw [map_add, C_eq_natCast, C_ofNat]
  rw [legendre_add_two, hcoeff, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (by positivity), C_1,
    one_mul]

/-- Bonnet's recurrence evaluated at a point. -/
theorem add_two_mul_legendre_add_two_eval (n : ℕ) (x : ℝ) : (n + 2) * (legendre (n + 2)).eval x =
    (2 * n + 3) * x * (legendre (n + 1)).eval x - (n + 1) * (legendre n).eval x := by
  simpa using congrArg (eval x) (add_two_mul_legendre_add_two n)

/-- The three-term recurrence evaluated at a point and solved for `Pₙ₊₂ (x)`. -/
theorem legendre_add_two_eval (n : ℕ) (x : ℝ) : (legendre (n + 2)).eval x =
    ((2 * n + 3) * x * (legendre (n + 1)).eval x - (n + 1) * (legendre n).eval x) / (n + 2) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact add_two_mul_legendre_add_two_eval n x

/-- Mathlib's shifted Legendre polynomial evaluated at `x` equals `Pₙ (1 - 2x)`. -/
theorem shiftedLegendre_eval_eq_legendre_eval (n : ℕ) (x : ℝ) :
    ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x = (legendre n).eval (1 - 2 * x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [shiftedLegendre_zero]
  | one => simp [shiftedLegendre_one]
  | more n h₀ h₁ =>
    have h := TauCeti.shiftedLegendre_eval₂_succ_succ n x
    rw [eval₂_eq_eval_map, eval₂_eq_eval_map, eval₂_eq_eval_map, h₀, h₁,
      ← add_two_mul_legendre_add_two_eval] at h
    exact mul_left_cancel₀ (by positivity : (n + 2 : ℝ) ≠ 0) h

/-- `P₂ = (3X² - 1) / 2`. -/
theorem legendre_two : legendre 2 = C 2⁻¹ * (3 * X ^ 2 - 1) := by
  rw [legendre_add_two]
  simp only [Nat.cast_zero, zero_add, mul_zero, legendre_one, legendre_zero]
  ring

/-- `P₃ = (5X³ - 3X) / 2`. -/
theorem legendre_three : legendre 3 = C 2⁻¹ * (5 * X ^ 3 - 3 * X) := by
  refine Polynomial.funext fun x => ?_
  rw [legendre_add_two_eval, legendre_two]
  simp only [Nat.cast_one, legendre_one, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_ofNat,
    eval_one]
  ring

/-- Every Legendre polynomial takes the value `1` at `1`. -/
@[simp] theorem legendre_eval_one (n : ℕ) : (legendre n).eval 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have h := add_two_mul_legendre_add_two_eval n 1
    rw [h₀, h₁] at h
    exact mul_left_cancel₀ (by positivity : (n + 2 : ℝ) ≠ 0) (by linear_combination h)

/-- **Parity** of the Legendre polynomials: `Pₙ (-X) = (-1)ⁿ Pₙ`. -/
theorem legendre_comp_neg_X (n : ℕ) : (legendre n).comp (-X) = (-1) ^ n * legendre n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have hne : (n + 2 : ℝ[X]) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    refine mul_left_cancel₀ hne ?_
    have h := congrArg (·.comp (-X)) (add_two_mul_legendre_add_two n)
    simp only [mul_comp, sub_comp, add_comp, natCast_comp, ofNat_comp, one_comp, X_comp, h₀, h₁,
      Nat.cast_ofNat] at h
    linear_combination h - (-1) ^ n * add_two_mul_legendre_add_two n

/-- Parity of the Legendre polynomials, evaluated at a point. -/
@[simp] theorem legendre_eval_neg (n : ℕ) (x : ℝ) :
    (legendre n).eval (-x) = (-1) ^ n * (legendre n).eval x := by
  simpa using congrArg (eval x) (legendre_comp_neg_X n)

/-- `Pₙ (-1) = (-1)ⁿ`. -/
theorem legendre_eval_neg_one (n : ℕ) : (legendre n).eval (-1) = (-1) ^ n := by
  simp [legendre_eval_neg]

/-- Bonnet's recurrence read off on coefficients. -/
theorem add_two_mul_coeff_legendre_add_two (n k : ℕ) :
    (n + 2) * (legendre (n + 2)).coeff (k + 1) =
      (2 * n + 3) * (legendre (n + 1)).coeff k - (n + 1) * (legendre n).coeff (k + 1) := by
  have h := congrArg (·.coeff (k + 1)) (add_two_mul_legendre_add_two n)
  simpa [add_mul, sub_mul, mul_assoc, coeff_X_mul] using h

/-- `Pₙ` has no coefficient above degree `n`. -/
private theorem coeff_legendre_of_lt {n k : ℕ} (h : n < k) : (legendre n).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [coeff_one, h.ne']
  | one => simp [coeff_X, h.ne']
  | more n h₀ h₁ =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h' := add_two_mul_coeff_legendre_add_two n k
    rw [h₀ (by omega), h₁ (by omega)] at h'
    exact (mul_eq_zero.mp (h'.trans (by ring))).resolve_left (by positivity)

/-- The coefficient of `Xⁿ` in `Pₙ`, which is its leading coefficient, is `(2n choose n) / 2ⁿ`. -/
@[simp] theorem coeff_legendre_self (n : ℕ) : (legendre n).coeff n = n.centralBinom / 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Nat.centralBinom]
  | more n _ h₁ =>
    have h := add_two_mul_coeff_legendre_add_two n (n + 1)
    rw [h₁, coeff_legendre_of_lt (n := n) (k := n + 1 + 1) (by omega)] at h
    have hc : ((n + 2 : ℕ) : ℝ) * (n + 2).centralBinom = 2 * (2 * (n + 1 : ℕ) + 1) *
        (n + 1).centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ (n + 1)
    push_cast at hc
    refine mul_left_cancel₀ (by positivity : (n + 2 : ℝ) ≠ 0) ?_
    rw [h, mul_zero, sub_zero, pow_succ 2 (n + 1)]
    field_simp
    linear_combination -hc

private theorem coeff_legendre_self_ne_zero (n : ℕ) : (legendre n).coeff n ≠ 0 := by
  rw [coeff_legendre_self]
  exact div_ne_zero (by exact_mod_cast n.centralBinom_ne_zero) (by positivity)

/-- No Legendre polynomial vanishes. -/
@[simp] theorem legendre_ne_zero (n : ℕ) : legendre n ≠ 0 := fun h =>
  coeff_legendre_self_ne_zero n (by rw [h, coeff_zero])

/-- `Pₙ` has degree exactly `n`. -/
@[simp] theorem natDegree_legendre (n : ℕ) : (legendre n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ h => coeff_legendre_of_lt (by exact_mod_cast h))
    (coeff_legendre_self_ne_zero n)

/-- `Pₙ` has degree exactly `n`. -/
@[simp] theorem degree_legendre (n : ℕ) : (legendre n).degree = n :=
  (degree_eq_iff_natDegree_eq (legendre_ne_zero n)).mpr (natDegree_legendre n)

/-- The Legendre polynomials as a `Polynomial.Sequence`, `Pₙ` having degree exactly `n`. -/
noncomputable def legendreSequence : Sequence ℝ :=
  ⟨legendre, degree_legendre⟩

@[simp]
theorem legendreSequence_apply (n : ℕ) : legendreSequence n = legendre n :=
  (rfl)

/-- The leading coefficient of `Pₙ` is `(2n choose n) / 2ⁿ`. -/
@[simp] theorem leadingCoeff_legendre (n : ℕ) :
    (legendre n).leadingCoeff = n.centralBinom / 2 ^ n := by
  rw [leadingCoeff, natDegree_legendre, coeff_legendre_self]

/-- One rung of the derivative ladder: the lowering relation at `n` gives the raising relation at
`n + 1`, through the derivative of Bonnet's recurrence. -/
private theorem derivative_legendre_add_two_of {n : ℕ}
    (h : X * derivative (legendre (n + 1)) =
      derivative (legendre n) + (n + 1 : ℝ[X]) * legendre (n + 1)) :
    derivative (legendre (n + 2)) =
      X * derivative (legendre (n + 1)) + (n + 2 : ℝ[X]) * legendre (n + 1) := by
  have hd := congrArg derivative (add_two_mul_legendre_add_two n)
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_natCast, derivative_ofNat,
    derivative_X, derivative_one, mul_zero, add_zero, zero_add, zero_mul, mul_one] at hd
  have hne : (n + 2 : ℝ[X]) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  refine mul_left_cancel₀ hne ?_
  linear_combination hd + (n + 1) * h

private theorem derivative_legendre_ladder (n : ℕ) :
    X * derivative (legendre (n + 1)) =
        derivative (legendre n) + (n + 1 : ℝ[X]) * legendre (n + 1) ∧
      (1 - X ^ 2) * derivative (legendre (n + 1)) =
        (n + 1 : ℝ[X]) * (legendre n - X * legendre (n + 1)) := by
  induction n with
  | zero => constructor <;> simp [sq]
  | succ n ih =>
    have hb := derivative_legendre_add_two_of ih.1
    have hr := add_two_mul_legendre_add_two n
    push_cast
    constructor
    · linear_combination X * hb - ih.2 - hr
    · linear_combination (1 - X ^ 2) * hb + X * ih.2 + X * hr

/-- The raising relation `P'ₙ₊₁ = X P'ₙ + (n + 1) Pₙ`. -/
theorem derivative_legendre_succ (n : ℕ) :
    derivative (legendre (n + 1)) = X * derivative (legendre n) + (n + 1 : ℝ[X]) * legendre n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := derivative_legendre_add_two_of (derivative_legendre_ladder n).1
    push_cast at h ⊢
    linear_combination h

/-- The lowering relation `X P'ₙ₊₁ = P'ₙ + (n + 1) Pₙ₊₁`. -/
theorem X_mul_derivative_legendre_succ (n : ℕ) :
    X * derivative (legendre (n + 1)) =
      derivative (legendre n) + (n + 1 : ℝ[X]) * legendre (n + 1) :=
  (derivative_legendre_ladder n).1

/-- The relation `(1 - X²) P'ₙ₊₁ = (n + 1) (Pₙ - X Pₙ₊₁)`, which expresses the derivative through
the family itself. -/
theorem one_sub_X_sq_mul_derivative_legendre_succ (n : ℕ) :
    (1 - X ^ 2) * derivative (legendre (n + 1)) =
      (n + 1 : ℝ[X]) * (legendre n - X * legendre (n + 1)) :=
  (derivative_legendre_ladder n).2

/-- **Legendre's differential equation** in Sturm–Liouville form:
`((1 - X²) P'ₙ)' = -n (n + 1) Pₙ`. -/
theorem derivative_one_sub_X_sq_mul_derivative_legendre (n : ℕ) :
    derivative ((1 - X ^ 2) * derivative (legendre n)) =
      -((n : ℝ[X]) * ((n : ℝ[X]) + 1)) * legendre n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [one_sub_X_sq_mul_derivative_legendre_succ]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_one,
      derivative_X, zero_mul, zero_add, one_mul]
    push_cast
    linear_combination -(n + 1 : ℝ[X]) * X_mul_derivative_legendre_succ n

/-- **Legendre's differential equation** in expanded form:
`(1 - X²) Pₙ'' = 2 X Pₙ' - n (n + 1) Pₙ`. -/
theorem one_sub_X_sq_mul_derivative_derivative_legendre (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (legendre n)) =
      2 * X * derivative (legendre n) - (n : ℝ[X]) * ((n : ℝ[X]) + 1) * legendre n := by
  have h := derivative_one_sub_X_sq_mul_derivative_legendre n
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_sq, zero_sub,
    C_ofNat] at h
  linear_combination h

section Orthogonality

open MeasureTheory intervalIntegral

/-- **Orthogonality of the Legendre polynomials** on `[-1, 1]`: distinct members are orthogonal
with respect to Lebesgue measure. -/
theorem integral_legendre_mul_legendre_of_ne {m n : ℕ} (h : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre n).eval x = 0 := by
  have hs := integral_derivative_mul_derivative_mul_comm (1 - X ^ 2) (legendre m) (legendre n)
    (a := -1) (b := 1) (by norm_num) (by norm_num)
  have e : ∀ (k : ℕ) (p q : ℝ[X]) (x : ℝ), eval x (-((k : ℝ[X]) * (k + 1)) * p * q) =
      -((k : ℝ) * (k + 1)) * (eval x p * eval x q) := fun k p q x => by
    simp only [eval_mul, eval_neg, eval_natCast, eval_add, eval_one]
    ring
  rw [derivative_one_sub_X_sq_mul_derivative_legendre,
    derivative_one_sub_X_sq_mul_derivative_legendre, mul_comm (legendre m)] at hs
  simp_rw [e, mul_comm (eval _ (legendre n)), intervalIntegral.integral_const_mul] at hs
  have hmn : (m : ℝ) * (m + 1) ≠ n * (n + 1) := by
    intro he
    have : m * (m + 1) = n * (n + 1) := by exact_mod_cast he
    rcases Nat.lt_or_gt_of_ne h with hlt | hlt
    · exact (Nat.mul_lt_mul'' hlt (Nat.succ_lt_succ hlt)).ne this
    · exact (Nat.mul_lt_mul'' hlt (Nat.succ_lt_succ hlt)).ne' this
  exact (mul_eq_zero.mp (by linear_combination hs : ((n : ℝ) * (n + 1) - m * (m + 1)) *
    ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre n).eval x = 0)).resolve_left
    (sub_ne_zero.mpr hmn.symm)

/-- **Bonnet's recurrence against a weight**: for `w : ℝ → E` with values in a real normed space
and integrable on `[-1, 1]`, Bonnet's recurrence `(n + 2) Pₙ₊₂ = (2n + 3) X Pₙ₊₁ - (n + 1) Pₙ`
integrated against `w` over `[-1, 1]`. With `w` a Legendre polynomial it computes the Legendre
normalisation; with `w = e^{i x t}` it relates the Fourier transforms of consecutive Legendre
polynomials. -/
theorem add_two_smul_integral_legendre_add_two_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) {w : ℝ → E}
    (hw : IntervalIntegrable w volume (-1) 1) :
    ((n : ℝ) + 2) • ∫ x in (-1 : ℝ)..1, (legendre (n + 2)).eval x • w x =
      (2 * n + 3 : ℝ) • (∫ x in (-1 : ℝ)..1, (x * (legendre (n + 1)).eval x) • w x) -
        ((n : ℝ) + 1) • ∫ x in (-1 : ℝ)..1, (legendre n).eval x • w x := by
  -- a continuous scalar function times `w` is integrable on `[-1, 1]`
  have hi : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable (fun x => g x • w x) volume (-1) 1 :=
    fun g hg => hw.continuousOn_smul hg.continuousOn
  simp_rw [← intervalIntegral.integral_smul, smul_smul]
  rw [← integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  refine integral_congr fun x _ => ?_
  rw [← sub_smul]
  congr 1
  linear_combination add_two_mul_legendre_add_two_eval n x

/-- **Normalisation of the Legendre polynomials**: `∫₋₁¹ Pₙ² = 2 / (2n + 1)`. -/
theorem integral_legendre_mul_self (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (legendre n).eval x = 2 / (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    simp only [legendre_one, eval_X, ← sq]
    rw [integral_pow]
    norm_num
  | more n _ h₁ =>
    -- pair the recurrence for `Pₙ₊₂` with `Pₙ₊₂`, and the one for `Pₙ₊₃` with `Pₙ₊₁`;
    -- both produce the mixed integral `K = ∫ x Pₙ₊₁ Pₙ₊₂`
    have hA := add_two_smul_integral_legendre_add_two_smul n
      ((legendre (n + 2)).continuous.intervalIntegrable _ _)
    have hB := add_two_smul_integral_legendre_add_two_smul (n + 1)
      ((legendre (n + 1)).continuous.intervalIntegrable _ _)
    simp only [smul_eq_mul] at hA hB
    rw [integral_legendre_mul_legendre_of_ne (by omega : n ≠ n + 2), mul_zero, sub_zero] at hA
    rw [integral_legendre_mul_legendre_of_ne (by omega : n + 1 + 2 ≠ n + 1), h₁, mul_zero] at hB
    have hK : ∫ x in (-1 : ℝ)..1, x * (legendre (n + 1 + 1)).eval x * (legendre (n + 1)).eval x =
        ∫ x in (-1 : ℝ)..1, x * (legendre (n + 1)).eval x * (legendre (n + 2)).eval x :=
      integral_congr fun x _ => by ring
    rw [hK] at hB
    set K := ∫ x in (-1 : ℝ)..1, x * (legendre (n + 1)).eval x * (legendre (n + 2)).eval x
    have h3 : (2 * n + 3 : ℝ) * (2 / (2 * n + 3)) = 2 := by field_simp
    push_cast at hB ⊢
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ (by positivity : (n + 2 : ℝ) ≠ 0) ?_
    linear_combination (2 * n + 5) * hA - (2 * n + 3) * hB + (n + 2) * h3

/-- **The Legendre orthogonality relation**:
`∫₋₁¹ Pₘ Pₙ = if m = n then 2 / (2n + 1) else 0`. -/
theorem integral_legendre_mul_legendre (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre n).eval x =
      if m = n then (2 / (2 * n + 1) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    exact integral_legendre_mul_self m
  · exact integral_legendre_mul_legendre_of_ne h

/-- The Legendre orthogonality relation as a set integral over `[-1, 1]`, the form in which it
enters the `L²` inner product on `Set.Icc (-1) 1`. -/
theorem setIntegral_Icc_legendre_mul_legendre (m n : ℕ) :
    ∫ x in Set.Icc (-1 : ℝ) 1, (legendre m).eval x * (legendre n).eval x =
      if m = n then (2 / (2 * n + 1) : ℝ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_legendre_mul_legendre]

/-- Transfer a shifted Legendre integral to `[-1, 1]` by the substitution `x = (1 - t) / 2`. -/
private theorem setIntegral_Ioc_mul_shiftedLegendre_eq_half_integral (n : ℕ) (w : ℝ → ℝ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, w x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1,
        w ((1 - t) / 2) * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - t) / 2) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  let f (t : ℝ) :=
    w ((1 - t) / 2) * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - t) / 2)
  have hx (x : ℝ) : (1 - (1 - 2 * x)) / 2 = x := by ring
  simpa only [f, hx, mul_one, mul_zero, sub_zero, smul_eq_mul,
    show (1 : ℝ) - 2 = -1 by norm_num] using
    intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1) f two_ne_zero 1

/-- Mathlib's shifted Legendre polynomials are orthogonal on `(0, 1]` with squared norm
`1/(2n+1)`. -/
theorem setIntegral_Ioc_shiftedLegendre_mul_shiftedLegendre (m n : ℕ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval x *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  rw [setIntegral_Ioc_mul_shiftedLegendre_eq_half_integral, TauCeti.Real.integral_legP_mul_legP]
  split_ifs <;> ring

/-- The shifted Legendre polynomial of degree `n` is orthogonal on `(0, 1]` to every real
polynomial of degree less than `n`. -/
theorem setIntegral_Ioc_eval_mul_shiftedLegendre_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    ∫ x in Set.Ioc (0 : ℝ) 1, q.eval x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      0 := by
  let affine : ℝ[X] := C (-1 / 2) * X + C (1 / 2)
  have haffine : affine.degree = 1 := degree_linear (by norm_num)
  have hcomp : (q.comp affine).degree < n := by
    rwa [degree_comp (by rw [haffine]; exact zero_lt_one), haffine, mul_one]
  have heval (t : ℝ) : (q.comp affine).eval t = q.eval ((1 - t) / 2) := by
    simp only [affine, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  rw [setIntegral_Ioc_mul_shiftedLegendre_eq_half_integral, ← mul_zero (2 : ℝ)⁻¹]
  congr 1
  simpa only [heval] using integral_eval_mul_legP_eq_zero (q.comp affine) hcomp

end Orthogonality

end Polynomial

end EpsilonEridani
