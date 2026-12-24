/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The tail-sum formula

For a sequence `a : ℕ → α` in a canonically ordered additive monoid that is a complete lattice
with the order topology's monotone-convergence property, such as `ℝ≥0∞`, the sum of `n • a n`
equals the sum over `k` of the tails `∑' m, a (m + (k + 1))` beyond `k`
(`EpsilonEridani.tsum_nsmul_eq_tsum_tsum_add`). Every sum converges in such a monoid, so the
identity needs no summability hypothesis. Read for the probabilities `a n = ℙ(N = n)` of an
`ℕ`-valued quantity `N`, it is `𝔼 N = ∑ₖ ℙ(N > k)`: it turns an expected count into a sum of the
probabilities of the events "more than `k`", which are often what a construction computes
directly.
-/

public section

open Finset

namespace EpsilonEridani

variable {α : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
  [TopologicalSpace α] [SupConvergenceClass α] [ContinuousAdd α] [T3Space α]

/-- **The tail-sum formula.** In a canonically ordered complete-lattice monoid such as `ℝ≥0∞`, the
sum of `n • a n` is the sum over `k` of the tails `∑' m, a (m + (k + 1))` of `a` beyond `k`. For
`a n = ℙ(N = n)` this is `𝔼 N = ∑ₖ ℙ(N > k)`. -/
theorem tsum_nsmul_eq_tsum_tsum_add (a : ℕ → α) :
    ∑' n : ℕ, n • a n = ∑' k : ℕ, ∑' m : ℕ, a (m + (k + 1)) := by
  -- Both sides sum `a n` over the pairs `k < n`, the left one grouped by `n`, the right by `k`.
  have hcount : ∀ n : ℕ, ∑' k : ℕ, (if k < n then a n else 0) = n • a n := fun n => by
    rw [tsum_eq_sum (s := range n) fun k hk => by simp_all,
      sum_ite_of_true fun k hk => mem_range.1 hk, sum_const, card_range]
  have htail : ∀ k : ℕ, ∑' n : ℕ, (if k < n then a n else 0) = ∑' m : ℕ, a (m + (k + 1)) :=
    fun k => by
      rw [← Summable.sum_add_tsum_nat_add' (f := fun n : ℕ => if k < n then a n else 0)
        (k := k + 1) CompleteLattice.summable, sum_eq_zero fun i hi => by simp at hi ⊢; omega,
        zero_add]
      exact tsum_congr fun m => by simp [show k < m + (k + 1) by omega]
  calc ∑' n : ℕ, n • a n = ∑' n : ℕ, ∑' k : ℕ, (if k < n then a n else 0) := by
        simp_rw [hcount]
    _ = ∑' k : ℕ, ∑' n : ℕ, (if k < n then a n else 0) := tsum_comm
    _ = ∑' k : ℕ, ∑' m : ℕ, a (m + (k + 1)) := by simp_rw [htail]

end EpsilonEridani
