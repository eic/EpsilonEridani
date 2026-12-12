/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.Mathematics.Analysis.Asymptotics.ApproximatesToOrder.Log

/-!
# Approximations to a given order in a small positive parameter

An expansion in a small positive parameter `λ`, such as a power-counting ratio of a factorization
theorem or the velocity of an effective field theory, is accurate to order `n` when it reproduces
the expanded function up to a remainder `O(λ ^ n)` as `λ → 0⁺`. This module names that relation,
`ApproximatesToOrder`, records that it weakens as the order decreases and is reflexive, symmetric
and transitive, and proves that the coefficient of a correction to such an approximation is
unique: two coefficients that each improve an approximation from order `n` to order `n + 1` are
equal, and a nonvanishing one is detectable in the accuracy of the approximation without it.

The limit is taken from *above*, along `𝓝[>] 0`: the parameter is positive, and it is positivity
that makes `λ ^ n` nonvanishing along the filter, on which the uniqueness of the coefficients of
such expansions depends.

`ApproximatesToOrder` is the case without logarithms of `ApproximatesToOrderLog`
(`approximatesToOrderLog_zero`), and its API is derived from that of the more general relation.

## Main definitions

* `ApproximatesToOrder W Wapp n`: `W λ - Wapp λ = O(λ ^ n)` as `λ → 0⁺`
  (`approximatesToOrder_def`).

## Main results

* `approximatesToOrderLog_zero`: `ApproximatesToOrder` is `ApproximatesToOrderLog` with no power
  of the logarithm; `ApproximatesToOrder.approximatesToOrderLog` and
  `ApproximatesToOrderLog.approximatesToOrder` pass between the two relations.
* `ApproximatesToOrder.mono`: an approximation accurate to order `n` is accurate to every lower
  order.
* `ApproximatesToOrder.refl`, `ApproximatesToOrder.symm`, `ApproximatesToOrder.trans`: the
  relation to a fixed order is reflexive, symmetric and transitive.
* `ApproximatesToOrder.congr_sub`: it depends on the two functions only through their difference.
* `ApproximatesToOrder.coeff_unique`: the coefficient of a correction that improves an
  approximation from order `n` to order `n + 1` is unique: it is fixed by the expanded function
  and its lower-order approximation, and is not a convention.
* `ApproximatesToOrder.of_add_mul_pow`: a correction is genuinely subleading: without it, the
  approximation is still accurate to order `n`.
* `ApproximatesToOrder.not_succ_of_coeff_ne_zero`: a nonvanishing correction
  is detectable: without it, the approximation is not accurate to order `n + 1`.
-/

public section

open Filter Topology Asymptotics

namespace EpsilonEridani

/-- `ApproximatesToOrder W Wapp n` states that `Wapp` reproduces `W` with a remainder
bounded by `λ ^ n` as the small parameter `λ` tends to zero from above,
`W λ - Wapp λ = O(λ ^ n)`. -/
def ApproximatesToOrder (W Wapp : ℝ → ℝ) (n : ℕ) : Prop :=
  (fun lam => W lam - Wapp lam) =O[𝓝[>] 0] fun lam => lam ^ n

/-- Unfolding `ApproximatesToOrder` into its remainder bound. -/
theorem approximatesToOrder_def {W Wapp : ℝ → ℝ} {n : ℕ} :
    ApproximatesToOrder W Wapp n ↔ (fun lam => W lam - Wapp lam) =O[𝓝[>] 0] fun lam => lam ^ n :=
  Iff.rfl

/-- With no power of the logarithm, `ApproximatesToOrderLog` is `ApproximatesToOrder`. -/
@[simp]
theorem approximatesToOrderLog_zero {W Wapp : ℝ → ℝ} {n : ℕ} :
    ApproximatesToOrderLog W Wapp n 0 ↔ ApproximatesToOrder W Wapp n := by
  simp only [approximatesToOrderLog_def, approximatesToOrder_def, pow_zero, mul_one]

/-- An approximation accurate to order `λ ^ n` is accurate to order `λ ^ n` up to any power of the
logarithm. -/
theorem ApproximatesToOrder.approximatesToOrderLog {W Wapp : ℝ → ℝ} {n : ℕ}
    (h : ApproximatesToOrder W Wapp n) (m : ℕ) : ApproximatesToOrderLog W Wapp n m :=
  (approximatesToOrderLog_zero.2 h).mono le_rfl m.zero_le

/-- An approximation to order `λ ^ (n + 1)` up to logarithms is accurate to order `λ ^ n`. -/
theorem ApproximatesToOrderLog.approximatesToOrder {W Wapp : ℝ → ℝ} {n m : ℕ}
    (h : ApproximatesToOrderLog W Wapp (n + 1) m) : ApproximatesToOrder W Wapp n :=
  approximatesToOrderLog_zero.1 (h.mono_of_lt n.lt_succ_self 0)

/-- Every function approximates itself to every order. -/
lemma ApproximatesToOrder.refl (W : ℝ → ℝ) (n : ℕ) : ApproximatesToOrder W W n :=
  approximatesToOrderLog_zero.1 (ApproximatesToOrderLog.refl W n 0)

/-- An approximation accurate to order `n` is accurate to every lower order. -/
lemma ApproximatesToOrder.mono {W Wapp : ℝ → ℝ} {m n : ℕ}
    (h : ApproximatesToOrder W Wapp n) (hmn : m ≤ n) :
    ApproximatesToOrder W Wapp m :=
  approximatesToOrderLog_zero.1 ((approximatesToOrderLog_zero.2 h).mono hmn le_rfl)

/-- An approximation accurate to order `n` stays so when the functions are changed without
changing their difference. -/
lemma ApproximatesToOrder.congr_sub {W Wapp W' Wapp' : ℝ → ℝ} {n : ℕ}
    (h : ApproximatesToOrder W Wapp n) (he : ∀ lam, W lam - Wapp lam = W' lam - Wapp' lam) :
    ApproximatesToOrder W' Wapp' n :=
  approximatesToOrderLog_zero.1 ((approximatesToOrderLog_zero.2 h).congr_sub he)

/-- Approximation is symmetric in the two functions: negating the remainder preserves its
bound. -/
lemma ApproximatesToOrder.symm {W Wapp : ℝ → ℝ} {n : ℕ} (h : ApproximatesToOrder W Wapp n) :
    ApproximatesToOrder Wapp W n :=
  approximatesToOrderLog_zero.1 (approximatesToOrderLog_zero.2 h).symm

/-- If `W₂` approximates `W₁` and `W₃` approximates `W₂` to order `n`, then `W₃` approximates `W₁`
to order `n`. -/
lemma ApproximatesToOrder.trans {W₁ W₂ W₃ : ℝ → ℝ} {n : ℕ}
    (h₁₂ : ApproximatesToOrder W₁ W₂ n) (h₂₃ : ApproximatesToOrder W₂ W₃ n) :
    ApproximatesToOrder W₁ W₃ n :=
  approximatesToOrderLog_zero.1
    ((approximatesToOrderLog_zero.2 h₁₂).trans (approximatesToOrderLog_zero.2 h₂₃))

/-! ### Uniqueness of the coefficient of a correction -/

/-- **The coefficient of a correction at a given order is unique.** If two coefficients each
improve an approximation from order `n` to order `n + 1`, they are equal.

The coefficient is therefore a determination made by the expanded function together with its
lower-order approximation, and not a convention of whoever writes the expansion down. -/
lemma ApproximatesToOrder.coeff_unique {W Wlp : ℝ → ℝ} {n : ℕ} {c₁ c₂ : ℝ}
    (h₁ : ApproximatesToOrder W (fun lam => Wlp lam + c₁ * lam ^ n) (n + 1))
    (h₂ : ApproximatesToOrder W (fun lam => Wlp lam + c₂ * lam ^ n) (n + 1)) :
    c₁ = c₂ :=
  ApproximatesToOrderLog.coeff_unique (m := 0) (m' := 0) (Or.inl n.lt_succ_self)
    (by simpa using h₁) (by simpa using h₂)

/-- **The lower-order approximation keeps its own accuracy.** If including the order-`n`
coefficient gives an approximation accurate to order `n + 1`, then the lower-order approximation
on its own is accurate to order `n`: the correction is genuinely subleading. -/
lemma ApproximatesToOrder.of_add_mul_pow {W Wlp : ℝ → ℝ} {n : ℕ} {c : ℝ}
    (h : ApproximatesToOrder W (fun lam => Wlp lam + c * lam ^ n) (n + 1)) :
    ApproximatesToOrder W Wlp n :=
  approximatesToOrderLog_zero.1 <| ApproximatesToOrderLog.of_add_mul (m' := 0)
    (Or.inl n.lt_succ_self) (by simpa using h)

/-- **A nonvanishing correction is detectable.** If the order-`n` coefficient is nonzero then the
lower-order approximation alone is *not* accurate to order `n + 1`.

Together with `ApproximatesToOrder.coeff_unique` this is what keeps an interface of correction
coefficients from being vacuous: the correction can neither be dropped nor be chosen. -/
lemma ApproximatesToOrder.not_succ_of_coeff_ne_zero {W Wlp : ℝ → ℝ} {n : ℕ}
    {c : ℝ} (h : ApproximatesToOrder W (fun lam => Wlp lam + c * lam ^ n) (n + 1))
    (hc : c ≠ 0) : ¬ ApproximatesToOrder W Wlp (n + 1) := fun hlp =>
  ApproximatesToOrderLog.not_of_coeff_ne_zero (m := 0) (m' := 0) (Or.inl n.lt_succ_self)
    (by simpa using h) hc (approximatesToOrderLog_zero.2 hlp)

end EpsilonEridani
