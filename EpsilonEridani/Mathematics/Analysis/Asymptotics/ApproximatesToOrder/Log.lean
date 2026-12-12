/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Asymptotics.ApproximatesToOrder.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import EpsilonEridani.Mathematics.Analysis.Asymptotics.TruncatedExpansion
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Approximations to a given order up to powers of a logarithm

The remainder of an expansion in a small positive parameter `λ` is often not a pure power of `λ`
but a power times a power of `log λ`: an infrared-sensitive quantity at one loop carries
`λ ^ n log λ`, a Sudakov double logarithm `λ ^ n log² λ`, and an approximation that is claimed to
be accurate to order `λ ^ n` can fail by exactly such a logarithm. This module refines
`ApproximatesToOrder` accordingly.

`ApproximatesToOrderLog W Wapp n m` states that `W λ - Wapp λ = O(λ ^ n |log λ| ^ m)` as
`λ → 0⁺`. The gauge functions `λ ^ n |log λ| ^ m` are ordered lexicographically near `0⁺`: a
higher power of `λ` beats every power of the logarithm, and at a fixed power of `λ` a lower
power of `|log λ|` is smaller. Everything below is a consequence of that ordering, which is
proved first.

## Main definitions

* `ApproximatesToOrderLog W Wapp n m`: `W λ - Wapp λ = O(λ ^ n |log λ| ^ m)` as `λ → 0⁺`
  (`approximatesToOrderLog_def`).

## Main results

* `isLittleO_pow_mul_abs_log_pow`: `λ ^ n' |log λ| ^ m' = o(λ ^ n |log λ| ^ m)` as `λ → 0⁺`
  whenever `n < n'`, or `n = n'` and `m' < m`.
* `approximatesToOrderLog_zero`: with no logarithm the relation is `ApproximatesToOrder`.
* `ApproximatesToOrderLog.mono`, `ApproximatesToOrderLog.mono_of_lt`: the relation weakens as the
  power of `λ` decreases and as the power of the logarithm increases, and a strict decrease of the
  power of `λ` absorbs any power of the logarithm.
* `ApproximatesToOrderLog.approximatesToOrder`: an approximation to order `λ ^ (n + 1)` up to
  logarithms is accurate to order `λ ^ n`.
* `ApproximatesToOrderLog.add`, `ApproximatesToOrderLog.mul_left`: closure under sums and under
  multiplication by a function bounded by a power of `|log λ|`, which raises the power of the
  logarithm by that amount.
* `ApproximatesToOrderLog.coeff_unique`: the coefficient of `λ ^ n |log λ| ^ m` in an expansion
  whose remainder is of strictly smaller order is unique, extending
  `ApproximatesToOrder.coeff_unique`.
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

/-! ### The gauge functions `λ ^ n |log λ| ^ m` near `0⁺` -/

/-- `|log x|` tends to infinity as `x → 0⁺`. -/
theorem tendsto_abs_log_nhdsGT_zero : Tendsto (fun x : ℝ => |log x|) (𝓝[>] 0) atTop :=
  tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero

/-- At a fixed power of `x`, fewer powers of the logarithm are asymptotically smaller as `x → 0⁺`:
`x ^ n |log x| ^ m' = o(x ^ n |log x| ^ m)` for `m' < m`. -/
theorem isLittleO_pow_mul_abs_log_pow_of_lt_right (n : ℕ) {m m' : ℕ} (hm : m' < m) :
    (fun x : ℝ => x ^ n * |log x| ^ m') =o[𝓝[>] 0] fun x => x ^ n * |log x| ^ m :=
  (isBigO_refl (fun x : ℝ => x ^ n) _).mul_isLittleO
    ((isLittleO_pow_pow_atTop_of_lt hm).comp_tendsto tendsto_abs_log_nhdsGT_zero)

/-- The gauge functions are monotone near `0⁺`: `x ^ n' |log x| ^ m = O(x ^ n |log x| ^ m')` when
`n ≤ n'` and `m ≤ m'`. -/
theorem isBigO_pow_mul_abs_log_pow {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    (fun x : ℝ => x ^ n' * |log x| ^ m) =O[𝓝[>] 0] fun x => x ^ n * |log x| ^ m' := by
  refine ((isBigO_pow_pow hn).mono nhdsWithin_le_nhds).mul ?_
  rcases hm.eq_or_lt with rfl | hm
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_pow_atTop_of_lt hm).isBigO.comp_tendsto tendsto_abs_log_nhdsGT_zero

/-- A higher power of `x` beats every power of the logarithm as `x → 0⁺`:
`x ^ n' |log x| ^ m' = o(x ^ n |log x| ^ m)` for `n < n'`, whatever `m` and `m'` are. -/
theorem isLittleO_pow_mul_abs_log_pow_of_lt_left {n n' : ℕ} (hn : n < n') (m m' : ℕ) :
    (fun x : ℝ => x ^ n' * |log x| ^ m') =o[𝓝[>] 0] fun x => x ^ n * |log x| ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  -- `x |log x| ^ m' → 0`, from Mathlib's `|log x| ^ m' = o(x⁻¹)`.
  have hlog : (fun x : ℝ => x * |log x| ^ m') =o[𝓝[>] 0] fun _ => (1 : ℝ) := by
    refine ((isBigO_refl (fun x : ℝ => x) _).mul_isLittleO
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (m' : ℝ) (s := -1) (by norm_num))).congr' ?_ ?_
    · exact Eventually.of_forall fun x => by simp [rpow_natCast]
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [rpow_neg_one, mul_inv_cancel₀ hx.ne']
  -- The remaining power `x ^ k`, `n' = n + k + 1`, is bounded near `0`.
  have hpow : (fun x : ℝ => x ^ k) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((continuous_pow _).tendsto' 0 _ rfl).isBigO_one ℝ |>.mono nhdsWithin_le_nhds
  have hsmall := (isBigO_pow_mul_abs_log_pow (n := n) le_rfl (Nat.zero_le m)).mul_isLittleO
    (hpow.mul_isLittleO hlog)
  exact hsmall.congr (fun x => by ring) fun x => by simp

/-- **The gauge functions are ordered lexicographically near `0⁺`.**
`x ^ n' |log x| ^ m' = o(x ^ n |log x| ^ m)` whenever `n < n'`, or `n = n'` and `m' < m`. -/
theorem isLittleO_pow_mul_abs_log_pow {n n' m m' : ℕ} (h : n < n' ∨ n = n' ∧ m' < m) :
    (fun x : ℝ => x ^ n' * |log x| ^ m') =o[𝓝[>] 0] fun x => x ^ n * |log x| ^ m := by
  rcases h with hn | ⟨rfl, hm⟩
  · exact isLittleO_pow_mul_abs_log_pow_of_lt_left hn m m'
  · exact isLittleO_pow_mul_abs_log_pow_of_lt_right n hm

/-- The gauge functions do not vanish near `0⁺`. -/
theorem eventually_pow_mul_abs_log_pow_ne_zero (n m : ℕ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ n * |log x| ^ m ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, tendsto_abs_log_nhdsGT_zero.eventually_ge_atTop 1]
    with x (hx : 0 < x) hlog
  positivity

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

/-- With no power of the logarithm, `ApproximatesToOrderLog` is `ApproximatesToOrder`. -/
@[simp]
theorem approximatesToOrderLog_zero :
    ApproximatesToOrderLog W Wapp n 0 ↔ ApproximatesToOrder W Wapp n := by
  simp only [approximatesToOrderLog_def, approximatesToOrder_def, pow_zero, mul_one]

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
  h.neg_left.congr_left fun lam => neg_sub (W lam) (Wapp lam)

/-- The relation to a fixed order is transitive. -/
theorem trans (h₁₂ : ApproximatesToOrderLog W₁ W₂ n m) (h₂₃ : ApproximatesToOrderLog W₂ W₃ n m) :
    ApproximatesToOrderLog W₁ W₃ n m :=
  (h₁₂.add h₂₃).congr_left fun _ => sub_add_sub_cancel _ _ _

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
  IsBigO.trans h (isBigO_pow_mul_abs_log_pow hn hm)

/-- A strictly lower power of `λ` absorbs every power of the logarithm: an approximation accurate
to order `λ ^ n |log λ| ^ m` is accurate to order `λ ^ n' |log λ| ^ m'` for `n' < n` and every
`m'`. -/
theorem mono_of_lt (h : ApproximatesToOrderLog W Wapp n m) (hn : n' < n) (m' : ℕ) :
    ApproximatesToOrderLog W Wapp n' m' :=
  IsBigO.trans h (isLittleO_pow_mul_abs_log_pow_of_lt_left hn m' m).isBigO

/-- An approximation to order `λ ^ (n + 1)` up to logarithms is accurate to order `λ ^ n`. -/
theorem approximatesToOrder (h : ApproximatesToOrderLog W Wapp (n + 1) m) :
    ApproximatesToOrder W Wapp n :=
  approximatesToOrderLog_zero.1 (h.mono_of_lt n.lt_succ_self 0)

/-! ### Uniqueness of the coefficient of `λ ^ n |log λ| ^ m` -/

/-- **The coefficient of `λ ^ n |log λ| ^ m` is unique.** If two coefficients each give an
approximation whose remainder `O(λ ^ n' |log λ| ^ m')` is of strictly smaller order than
`λ ^ n |log λ| ^ m` (that is, `n < n'`, or `n = n'` and `m' < m`), they are equal.

With `m = 0`, `n' = n + 1` and `m' = 0` this recovers `ApproximatesToOrder.coeff_unique`. -/
theorem coeff_unique {Wlp : ℝ → ℝ} {c₁ c₂ : ℝ} (hlt : n < n' ∨ n = n' ∧ m' < m)
    (h₁ : ApproximatesToOrderLog W (fun lam => Wlp lam + c₁ * (lam ^ n * |log lam| ^ m)) n' m')
    (h₂ : ApproximatesToOrderLog W (fun lam => Wlp lam + c₂ * (lam ^ n * |log lam| ^ m)) n' m') :
    c₁ = c₂ := by
  have hdiff : (fun lam : ℝ => (c₁ - c₂) * (lam ^ n * |log lam| ^ m)) =o[𝓝[>] 0]
      fun lam => lam ^ n * |log lam| ^ m :=
    (IsBigO.trans_isLittleO (h₁.symm.trans h₂) (isLittleO_pow_mul_abs_log_pow hlt)).congr_left
      fun _ => by ring
  by_contra hne
  exact isLittleO_irrefl (eventually_pow_mul_abs_log_pow_ne_zero n m).frequently
    ((isLittleO_const_mul_left_iff (sub_ne_zero.2 hne)).1 hdiff)

/-- **The lower-order approximation keeps its own accuracy.** If adding `c λ ^ n |log λ| ^ m` gives
an approximation with a remainder of strictly smaller order, the approximation without it is
accurate to order `λ ^ n |log λ| ^ m`. -/
theorem of_add_mul {Wlp : ℝ → ℝ} {c : ℝ} (hlt : n < n' ∨ n = n' ∧ m' < m)
    (h : ApproximatesToOrderLog W (fun lam => Wlp lam + c * (lam ^ n * |log lam| ^ m)) n' m') :
    ApproximatesToOrderLog W Wlp n m :=
  (IsBigO.add (IsBigO.trans h (isLittleO_pow_mul_abs_log_pow hlt).isBigO)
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
