/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Calculus.Polynomial
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Polynomial
import EpsilonEridani.Mathematics.Algebra.Order.Ring.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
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
* `span_range_legendre`, `dense_span_range_legendre`: the Legendre polynomials span
  the real polynomial ring, and their restrictions have dense span in `C([-1,1], ℝ)`;
* `legendre_comp_neg_X`: the parity relation `Pₙ (-X) = (-1)ⁿ Pₙ`;
* `legendre_eval_one`, `legendre_eval_neg_one`: `Pₙ (1) = 1` and `Pₙ (-1) = (-1)ⁿ`;
* `shiftedLegendre_map_eq_legendre_comp`, `legendre_comp_two_mul_X_sub_one`: Mathlib's shifted
  polynomial satisfies `Pₙ* (X) = Pₙ (1 - 2X)` and `Pₙ (2X - 1) = (-1)ⁿ Pₙ* (X)`;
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
  `∫₀¹ Pₘ* Pₙ* = if m = n then 1 / (2n + 1) else 0`.

Mathlib's `Polynomial.shiftedLegendre` is the integer-coefficient family on `[0, 1]` given by
explicit coefficients, with its Rodrigues formula. The identification with `Pₙ (1 - 2X)`
uses TauCeti's `shiftedLegendre_eval₂_succ_succ` for Bonnet's recurrence in the shifted variable.
Its orthogonality on `(0, 1]` follows from Legendre orthogonality by the substitution
`x = (1 - t) / 2`.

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

/-- Over the reals, Mathlib's shifted Legendre polynomial is `Pₙ (1 - 2X)`. -/
theorem shiftedLegendre_map_eq_legendre_comp (n : ℕ) :
    (shiftedLegendre n).map (Int.castRingHom ℝ) = (legendre n).comp (1 - 2 * X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [shiftedLegendre_zero]
  | one => simp [shiftedLegendre_one]
  | more n h₀ h₁ =>
    have hmap (k : ℕ) :
        (shiftedLegendre k).eval₂ (Int.castRingHom ℝ[X]) X =
          (shiftedLegendre k).map (Int.castRingHom ℝ) :=
      congrArg (fun f => (shiftedLegendre k).eval₂ f X) (RingHom.ext_int _ _)
    have h := TauCeti.shiftedLegendre_eval₂_succ_succ n (X : ℝ[X])
    have hl := congrArg (·.comp (1 - 2 * X)) (add_two_mul_legendre_add_two n)
    simp only [mul_comp, sub_comp, add_comp, natCast_comp, ofNat_comp, one_comp, X_comp,
      Nat.cast_ofNat] at hl
    simp only [hmap, h₀, h₁] at h
    rw [← hl] at h
    have hne : (n + 2 : ℝ[X]) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    exact mul_left_cancel₀ hne h

/-- Mathlib's shifted Legendre polynomial evaluated at `x` equals `Pₙ (1 - 2x)`. -/
theorem shiftedLegendre_eval_eq_legendre_eval (n : ℕ) (x : ℝ) :
    ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x = (legendre n).eval (1 - 2 * x) := by
  simp [shiftedLegendre_map_eq_legendre_comp, eval_comp]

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

/-- The factorization of `P₃(2x - 1)` at its three real roots. -/
theorem legendre_three_eval_two_mul_sub_one_eq_mul_sub_mul_sub_mul_sub (x : ℝ) :
    (legendre 3).eval (2 * x - 1) = 20 * (x - (1 - Real.sqrt (3 / 5)) / 2) *
      (x - 1 / 2) * (x - (1 + Real.sqrt (3 / 5)) / 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 5)
  simp only [legendre_three, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_ofNat]
  linear_combination (5 * x - 5 / 2) * hs

/-- The three roots of `P₃(2x - 1)` are in strictly increasing order inside `(0, 1)`. -/
theorem legendre_three_two_mul_sub_one_roots_ordered :
    let a : ℝ := (1 - Real.sqrt (3 / 5)) / 2
    let c : ℝ := (1 + Real.sqrt (3 / 5)) / 2
    (0 < a ∧ a < 1 / 2 ∧ 1 / 2 < c ∧ c < 1) ∧
      (legendre 3).eval (2 * a - 1) = 0 ∧ (legendre 3).eval (2 * (1 / 2) - 1) = 0 ∧
      (legendre 3).eval (2 * c - 1) = 0 := by
  intro a c
  have hs : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hs' : Real.sqrt (3 / 5) < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by norm_num)
  refine ⟨⟨by dsimp [a]; linarith, by dsimp [a]; linarith,
    by dsimp [c]; linarith, by dsimp [c]; linarith⟩, ?_, ?_, ?_⟩ <;>
    simp only [legendre_three_eval_two_mul_sub_one_eq_mul_sub_mul_sub_mul_sub, a, c,
      sub_self, mul_zero, zero_mul]

/-- The shifted evaluation `Pₙ(2x - 1)` is smooth. -/
theorem contDiff_eval_legendre_two_mul_sub_one (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x : ℝ => (legendre n).eval (2 * x - 1)) := by
  have haffine : ContDiff ℝ m (fun x : ℝ => 2 * x - 1) := by fun_prop
  simpa only [Function.comp_def, _root_.Polynomial.coe_aeval_eq_eval] using
    ((_root_.Polynomial.contDiff_aeval (𝕜 := ℝ) (legendre n) m).comp haffine)

/-- The signs of `P₃(2x - 1)` on the four open regions cut out by its three roots. -/
theorem eval_legendre_three_two_mul_sub_one_signs :
    let a : ℝ := (1 - Real.sqrt (3 / 5)) / 2
    let c : ℝ := (1 + Real.sqrt (3 / 5)) / 2
    (∀ x < a, (legendre 3).eval (2 * x - 1) < 0) ∧
      (∀ x ∈ Set.Ioo a (1 / 2), 0 < (legendre 3).eval (2 * x - 1)) ∧
      (∀ x ∈ Set.Ioo (1 / 2) c, (legendre 3).eval (2 * x - 1) < 0) ∧
      (∀ x > c, 0 < (legendre 3).eval (2 * x - 1)) := by
  obtain ⟨_, hab, hbc, _⟩ := legendre_three_two_mul_sub_one_roots_ordered.1
  simpa only [legendre_three_eval_two_mul_sub_one_eq_mul_sub_mul_sub_mul_sub] using
    (mul_sub_mul_sub_mul_sub_signs (k := (20 : ℝ)) (by norm_num) hab hbc)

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

/-- The reflected shifted Legendre polynomial is `Pₙ (2X - 1) = (-1)ⁿ Pₙ* (X)`. -/
theorem legendre_comp_two_mul_X_sub_one (n : ℕ) :
    (legendre n).comp (2 * X - 1) = C ((-1) ^ n) * (shiftedLegendre n).map (Int.castRingHom ℝ) := by
  have harg : (-X : ℝ[X]).comp (1 - 2 * X) = 2 * X - 1 := by
    rw [neg_comp, X_comp, neg_sub]
  rw [← harg, ← comp_assoc, legendre_comp_neg_X, mul_comp, pow_comp, neg_comp, one_comp,
    shiftedLegendre_map_eq_legendre_comp, map_pow, C_neg, C_1]

/-- The reflected shifted Legendre polynomial satisfies `Pₙ (2x - 1) = (-1)ⁿ Pₙ* (x)`. -/
theorem legendre_eval_two_mul_sub_one_eq_neg_one_pow_mul_shiftedLegendre (n : ℕ) (x : ℝ) :
    (legendre n).eval (2 * x - 1) =
      (-1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x := by
  simpa [eval_comp] using congrArg (eval x) (legendre_comp_two_mul_X_sub_one n)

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

/-- The Legendre polynomials span the real polynomial ring. -/
theorem span_range_legendre : Submodule.span ℝ (Set.range legendre) = ⊤ :=
  legendreSequence.span fun n ↦ isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (legendre_ne_zero n))

open Set in
/-- The Legendre polynomials restricted to `[-1, 1]` have dense span in `C([-1,1], ℝ)`. -/
theorem dense_span_range_legendre :
    Dense (Submodule.span ℝ (Set.range fun n ↦ (legendre n).toContinuousMapOn (Icc (-1 : ℝ) 1)) :
      Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  let J := Icc (-1 : ℝ) 1
  let A := (_root_.Polynomial.toContinuousMapOnAlgHom J).toLinearMap
  have hspan : Submodule.span ℝ (Set.range (A ∘ legendre)) = LinearMap.range A := by
    rw [Set.range_comp, ← Submodule.map_span, span_range_legendre, Submodule.map_top]
  have hrange : (LinearMap.range A : Set C(J, ℝ)) = polynomialFunctions J :=
    (polynomialFunctions_coe J).symm
  have hdense : Dense (Submodule.span ℝ (Set.range (A ∘ legendre)) : Set C(J, ℝ)) := by
    rw [hspan, hrange, dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
      polynomialFunctions_closure_eq_top]
    rfl
  simpa only [A, Function.comp_def, AlgHom.toLinearMap_apply,
    _root_.Polynomial.toContinuousMapOnAlgHom_apply] using hdense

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

/-- Transfer a weighted shifted Legendre integral to an ordinary Legendre integral on
`[-1, 1]` by the substitution `x = (1 - t) / 2`. -/
theorem setIntegral_Ioc_mul_shiftedLegendre_eq_half_integral (n : ℕ) (w : ℝ → ℝ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, w x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, w ((1 - t) / 2) * (legendre n).eval t := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  let f (t : ℝ) := w ((1 - t) / 2) * (legendre n).eval t
  calc
    _ = ∫ x in (0 : ℝ)..1, f (1 - 2 * x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [f, shiftedLegendre_eval_eq_legendre_eval, show (1 - (1 - 2 * x)) / 2 = x by ring]
    _ = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, f t := by
      have h := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1) f two_ne_zero 1
      norm_num only [mul_zero, mul_one, sub_zero, smul_eq_mul] at h
      rwa [one_div] at h

/-- Mathlib's shifted Legendre polynomials are orthogonal on `(0, 1]` with squared norm
`1/(2n+1)`. -/
theorem setIntegral_Ioc_shiftedLegendre_mul_shiftedLegendre (m n : ℕ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval x *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  rw [setIntegral_Ioc_mul_shiftedLegendre_eq_half_integral]
  simp_rw [shiftedLegendre_eval_eq_legendre_eval,
    show ∀ t : ℝ, 1 - 2 * ((1 - t) / 2) = t from fun t => by ring,
    integral_legendre_mul_legendre]
  split_ifs <;> ring

end Orthogonality

end Polynomial

end EpsilonEridani
