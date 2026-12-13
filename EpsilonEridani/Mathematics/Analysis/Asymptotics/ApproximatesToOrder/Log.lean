/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions

/-!
# Approximations to a given order up to powers of a logarithm

The remainder of an expansion in a small positive parameter `λ` is often not a pure power of `λ`
but a power times a power of `log λ`: an infrared-sensitive quantity at one loop carries
`λ ^ n log λ`, a Sudakov double logarithm `λ ^ n log² λ`, and an approximation that is claimed to
be accurate to order `λ ^ n` can fail by exactly such a logarithm. This module refines
`ApproximatesToOrder` accordingly.

`ApproximatesToOrderLog W Wapp n m` states that `W λ - Wapp λ = O(λ ^ n |log λ| ^ m)` as
`λ → 0⁺`. The gauge functions `λ ^ n |log λ| ^ m` are ordered lexicographically near `0⁺`
(`Asymptotics.isLittleO_pow_mul_abs_log_pow_nhdsGT_zero`): a higher power of `λ` beats every
power of the logarithm, and at a fixed power of `λ` a lower power of `|log λ|` is smaller. The
uniqueness and detectability of coefficients (`ApproximatesToOrderLog.coeff_unique`,
`ApproximatesToOrderLog.of_add_mul`, `ApproximatesToOrderLog.not_of_coeff_ne_zero`)
and `ApproximatesToOrderLog.mono_of_lt` rest on that ordering. The case `m = 0` is
`ApproximatesToOrder`, whose API is derived from this one.

## Main definitions

* `ApproximatesToOrderLog W Wapp n m`: `W λ - Wapp λ = O(λ ^ n |log λ| ^ m)` as `λ → 0⁺`
  (`approximatesToOrderLog_def`).

## Main results

* `ApproximatesToOrderLog.refl`, `ApproximatesToOrderLog.symm`, `ApproximatesToOrderLog.trans`:
  the relation at fixed indices is reflexive, symmetric and transitive, and
  `ApproximatesToOrderLog.congr_sub` depends on the two functions only through their difference.
* `ApproximatesToOrderLog.mono`, `ApproximatesToOrderLog.mono_of_lt`: the relation weakens as the
  power of `λ` decreases and as the power of the logarithm increases, and a strict decrease of the
  power of `λ` absorbs any power of the logarithm.
* `ApproximatesToOrderLog.add`, `ApproximatesToOrderLog.mul_left`: closure under sums and under
  multiplication by a function bounded by a power of `|log λ|`, which raises the power of the
  logarithm by that amount.
* `ApproximatesToOrderLog.coeff_unique`: the coefficient of `λ ^ n |log λ| ^ m` in an expansion
  whose remainder is of strictly smaller order is unique; `ApproximatesToOrder.coeff_unique` is
  the case `m = m' = 0`, `n' = n + 1`.
* `ApproximatesToOrderLog.not_of_coeff_ne_zero`: a nonvanishing such coefficient is detectable;
  `not_approximatesToOrderLog_pow_mul_abs_log_pow_succ` shows in particular that the power of the
  logarithm is not decoration: `λ ^ n |log λ| ^ (m + 1)` is not `O(λ ^ n |log λ| ^ m)`.

## References

* V. A. Smirnov, *Applied Asymptotic Expansions in Momenta and Masses*, Springer (2002), ch. 2,
  for expansions in a small parameter whose terms carry powers of its logarithm.
-/

public section

open Filter Topology Asymptotics Real

namespace EpsilonEridani

/-! ### The relation -/

/-- `ApproximatesToOrderLog W Wapp n m` states that `Wapp` reproduces `W` with a remainder
bounded by `λ ^ n |log λ| ^ m` as the small parameter `λ` tends to zero from above,
`W λ - Wapp λ = O(λ ^ n |log λ| ^ m)`. -/
def ApproximatesToOrderLog (W Wapp : ℝ → ℝ) (n m : ℕ) : Prop :=
  (fun lam => W lam - Wapp lam) =O[𝓝[>] 0] fun lam => lam ^ n * |log lam| ^ m

variable {W Wapp W₁ W₂ W₃ V₁ V₂ : ℝ → ℝ} {n n' m m' : ℕ}

/-- Unfolding `ApproximatesToOrderLog` into its remainder bound. -/
theorem approximatesToOrderLog_def :
    ApproximatesToOrderLog W Wapp n m ↔
      (fun lam => W lam - Wapp lam) =O[𝓝[>] 0] fun lam => lam ^ n * |log lam| ^ m :=
  Iff.rfl

namespace ApproximatesToOrderLog

/-- Every function approximates itself to every order. -/
theorem refl (W : ℝ → ℝ) (n m : ℕ) : ApproximatesToOrderLog W W n m := by
  simpa only [approximatesToOrderLog_def, sub_self] using
    isBigO_zero (fun lam : ℝ => lam ^ n * |log lam| ^ m) (𝓝[>] 0)

/-- The relation depends on the two functions only through their difference. -/
theorem congr_sub {W' Wapp' : ℝ → ℝ} (h : ApproximatesToOrderLog W Wapp n m)
    (he : ∀ lam, W lam - Wapp lam = W' lam - Wapp' lam) : ApproximatesToOrderLog W' Wapp' n m :=
  IsBigO.congr_left h he

/-- The relation is symmetric in the two functions. -/
theorem symm (h : ApproximatesToOrderLog W Wapp n m) : ApproximatesToOrderLog Wapp W n m :=
  (IsBigO.neg_left h).congr_left fun lam => neg_sub (W lam) (Wapp lam)

/-- The relation to a fixed order is transitive. -/
theorem trans (h₁₂ : ApproximatesToOrderLog W₁ W₂ n m) (h₂₃ : ApproximatesToOrderLog W₂ W₃ n m) :
    ApproximatesToOrderLog W₁ W₃ n m :=
  (IsBigO.add h₁₂ h₂₃).congr_left fun _ => sub_add_sub_cancel _ _ _

/-- **Closure under sums.** Approximations to the same order add. -/
theorem add (h₁ : ApproximatesToOrderLog W₁ V₁ n m) (h₂ : ApproximatesToOrderLog W₂ V₂ n m) :
    ApproximatesToOrderLog (fun lam => W₁ lam + W₂ lam) (fun lam => V₁ lam + V₂ lam) n m :=
  (IsBigO.add h₁ h₂).congr_left fun _ => by ring

/-- **Closure under multiplication by a logarithmically bounded function.** Multiplying both
functions by `g = O(|log λ| ^ k)` raises the power of the logarithm in the remainder by `k`. -/
theorem mul_left {g : ℝ → ℝ} {k : ℕ} (h : ApproximatesToOrderLog W Wapp n m)
    (hg : g =O[𝓝[>] 0] fun lam => |log lam| ^ k) :
    ApproximatesToOrderLog (fun lam => g lam * W lam) (fun lam => g lam * Wapp lam) n (m + k) :=
  (hg.mul h).congr (fun _ => by ring) fun _ => by ring

/-- **Monotonicity in both indices.** An approximation accurate to order `λ ^ n |log λ| ^ m` is
accurate to order `λ ^ n' |log λ| ^ m'` for every lower power `n' ≤ n` of `λ` and every higher
power `m ≤ m'` of the logarithm. -/
theorem mono (h : ApproximatesToOrderLog W Wapp n m) (hn : n' ≤ n) (hm : m ≤ m') :
    ApproximatesToOrderLog W Wapp n' m' :=
  IsBigO.trans h (isBigO_pow_mul_abs_log_pow_nhdsGT_zero hn hm)

/-- A strictly lower power of `λ` absorbs every power of the logarithm: an approximation accurate
to order `λ ^ n |log λ| ^ m` is accurate to order `λ ^ n' |log λ| ^ m'` for `n' < n` and every
`m'`. -/
theorem mono_of_lt (h : ApproximatesToOrderLog W Wapp n m) (hn : n' < n) (m' : ℕ) :
    ApproximatesToOrderLog W Wapp n' m' :=
  IsBigO.trans h (isLittleO_pow_mul_abs_log_pow_nhdsGT_zero_of_lt_left hn m' m).isBigO

/-! ### Uniqueness of the coefficient of `λ ^ n |log λ| ^ m` -/

/-- **The coefficient of `λ ^ n |log λ| ^ m` is unique.** If two coefficients each give an
approximation whose remainder `O(λ ^ n' |log λ| ^ m')` is of strictly smaller order than
`λ ^ n |log λ| ^ m` (that is, `n < n'`, or `n = n'` and `m' < m`), they are equal.

With `m = 0`, `n' = n + 1` and `m' = 0` this is `ApproximatesToOrder.coeff_unique`. -/
theorem coeff_unique {Wlp : ℝ → ℝ} {c₁ c₂ : ℝ} (hlt : n < n' ∨ n = n' ∧ m' < m)
    (h₁ : ApproximatesToOrderLog W (fun lam => Wlp lam + c₁ * (lam ^ n * |log lam| ^ m)) n' m')
    (h₂ : ApproximatesToOrderLog W (fun lam => Wlp lam + c₂ * (lam ^ n * |log lam| ^ m)) n' m') :
    c₁ = c₂ := by
  have hdiff : (fun lam : ℝ => (c₁ - c₂) * (lam ^ n * |log lam| ^ m)) =o[𝓝[>] 0]
      fun lam => lam ^ n * |log lam| ^ m :=
    (IsBigO.trans_isLittleO (h₁.symm.trans h₂)
      (isLittleO_pow_mul_abs_log_pow_nhdsGT_zero hlt)).congr_left
      fun _ => by ring
  by_contra hne
  exact isLittleO_irrefl (eventually_pow_mul_abs_log_pow_ne_zero_nhdsGT_zero n m).frequently
    ((isLittleO_const_mul_left_iff (sub_ne_zero.2 hne)).1 hdiff)

/-- **The lower-order approximation keeps its own accuracy.** If adding `c λ ^ n |log λ| ^ m` gives
an approximation with a remainder of strictly smaller order, the approximation without it is
accurate to order `λ ^ n |log λ| ^ m`. -/
theorem of_add_mul {Wlp : ℝ → ℝ} {c : ℝ} (hlt : n < n' ∨ n = n' ∧ m' < m)
    (h : ApproximatesToOrderLog W (fun lam => Wlp lam + c * (lam ^ n * |log lam| ^ m)) n' m') :
    ApproximatesToOrderLog W Wlp n m :=
  (IsBigO.add (IsBigO.trans h (isLittleO_pow_mul_abs_log_pow_nhdsGT_zero hlt).isBigO)
    ((isBigO_refl (fun lam : ℝ => lam ^ n * |log lam| ^ m) _).const_mul_left c)).congr_left
    fun _ => by ring

/-- **A nonvanishing coefficient of `λ ^ n |log λ| ^ m` is detectable.** If it is nonzero, the
approximation without it does not reach the accuracy of the remainder. -/
theorem not_of_coeff_ne_zero {Wlp : ℝ → ℝ} {c : ℝ} (hlt : n < n' ∨ n = n' ∧ m' < m)
    (h : ApproximatesToOrderLog W (fun lam => Wlp lam + c * (lam ^ n * |log lam| ^ m)) n' m')
    (hc : c ≠ 0) : ¬ ApproximatesToOrderLog W Wlp n' m' := fun hlp =>
  hc (coeff_unique hlt h (hlp.congr_sub fun _ => by ring))

end ApproximatesToOrderLog

/-- **The power of the logarithm is sharp.** `λ ^ n |log λ| ^ (m + 1)` is not
`O(λ ^ n |log λ| ^ m)` as `λ → 0⁺`; in particular (`m = 0`) `λ ^ n |log λ|` is not `O(λ ^ n)`,
so `ApproximatesToOrderLog` with a logarithm is strictly weaker than `ApproximatesToOrder`. -/
theorem not_approximatesToOrderLog_pow_mul_abs_log_pow_succ (n m : ℕ) :
    ¬ ApproximatesToOrderLog (fun lam => lam ^ n * |log lam| ^ (m + 1)) (fun _ => 0) n m :=
  ApproximatesToOrderLog.not_of_coeff_ne_zero (m := m + 1) (n' := n) (m' := m) (c := 1)
    (Or.inr ⟨rfl, m.lt_succ_self⟩)
    ((ApproximatesToOrderLog.refl _ n m).congr_sub fun _ => by ring) one_ne_zero

end EpsilonEridani
