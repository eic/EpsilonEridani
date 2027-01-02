/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
public import TauCeti.Combinatorics.Enumerative.Partition.MergeCount
import EpsilonEridani.Mathematics.Combinatorics.Enumerative.Partition.SmallExtensions
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Monomial

/-!
# Power sums of symmetric polynomials

When two is a unit, the second power sum and the square of the first power sum span the symmetric
homogeneous quadratics. The formulas expressing these power-sum products in monomial symmetric
polynomials use TauCeti's `psumPart_eq_sum_mergeCount_smul_msymm`. TauCeti's `msymmBasis` then
gives the spanning result. A monomial symmetric polynomial vanishes when its partition has more
parts than there are variables.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [Fintype σ]

/-- The power sum of positive degree `n` is the monomial symmetric polynomial for `(n)`. -/
theorem psum_eq_msymm_indiscrete [CommSemiring R] [DecidableEq σ] {n : ℕ} (hn : n ≠ 0) :
    psum σ R n = msymm σ R (.indiscrete n) := by
  classical
  rw [← psumPart_indiscrete σ R hn, TauCeti.psumPart_eq_sum_mergeCount_smul_msymm]
  rw [Finset.sum_eq_single_of_mem (.indiscrete n) (Finset.mem_univ _) ?_]
  · simp [Nat.Partition.mergeCount_self, Nat.Partition.indiscrete_parts hn]
  · intro ν _ hν
    have hzero : (Nat.Partition.indiscrete n).mergeCount ν = 0 := by
      by_contra h
      exact hν (Nat.Partition.dominates_indiscrete_iff.mp
        (Nat.Partition.dominates_of_mergeCount_ne_zero h))
    simp [hzero]

/-- The square of the first power sum is a sum of the monomial symmetric polynomials for
`(2)` and `(1, 1)`. The first is weighted by the merge count, and the second is doubled
and vanishes with fewer than two variables. -/
theorem psum_one_sq_eq_add_smul_msymm [CommSemiring R] [DecidableEq σ] :
    psum σ R 1 ^ 2 =
      ((TauCeti.Nat.Partition.ones 2).mergeCount (.indiscrete 2) : R) •
        msymm σ R (.indiscrete 2) + (2 : R) • msymm σ R (TauCeti.Nat.Partition.ones 2) := by
  classical
  have hprod : psumPart σ R (TauCeti.Nat.Partition.ones 2) = psum σ R 1 ^ 2 := by
    rw [psumPart, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate, Multiset.prod_replicate]
  have hdiag : (TauCeti.Nat.Partition.ones 2).mergeCount (TauCeti.Nat.Partition.ones 2) = 2 := by
    simp [Nat.Partition.mergeCount_self, TauCeti.Nat.Partition.ones_parts]
  rw [← hprod, TauCeti.psumPart_eq_sum_mergeCount_smul_msymm, Nat.Partition.univ_two,
    Finset.sum_pair Nat.Partition.indiscrete_two_ne_ones, hdiag]
  norm_num only [Nat.cast_ofNat]

/-- When two is a unit, the symmetric homogeneous quadratics are spanned by the second
power sum and the square of the first power sum. -/
theorem span_pair_psum_eq_symmetricHomogeneousSubmodule_two [CommRing R] (h2 : IsUnit (2 : R)) :
    Submodule.span R {psum σ R 2, psum σ R 1 ^ 2} =
      TauCeti.symmetricHomogeneousSubmodule σ R 2 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · have h₁ := psum_isSymmetric σ R 1
    have h₂ := TauCeti.isHomogeneous_psum (σ := σ) R 1
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact TauCeti.mem_symmetricHomogeneousSubmodule.mpr
        ⟨psum_isSymmetric σ R 2, TauCeti.isHomogeneous_psum R 2⟩
    · obtain rfl := Set.mem_singleton_iff.mp hp
      exact TauCeti.mem_symmetricHomogeneousSubmodule.mpr
        ⟨by simpa only [pow_two] using h₁.mul h₁, h₂.pow 2⟩
  · classical
    -- The two monomial symmetric polynomials lie in the power-sum span.
    let S := Submodule.span R {psum σ R 2, psum σ R 1 ^ 2}
    have hmμ : msymm σ R (.indiscrete 2) ∈ S := by
      rw [← psum_eq_msymm_indiscrete (by decide : 2 ≠ 0)]
      exact Submodule.subset_span (by simp)
    have hmν : msymm σ R (TauCeti.Nat.Partition.ones 2) ∈ S := by
      have hpow : psum σ R 1 ^ 2 ∈ S := Submodule.subset_span (by simp)
      rw [psum_one_sq_eq_add_smul_msymm] at hpow
      apply (S.smul_mem_iff_of_isUnit h2).mp
      simpa only [add_sub_cancel_left] using
        S.sub_mem hpow
          (S.smul_mem ((TauCeti.Nat.Partition.ones 2).mergeCount (.indiscrete 2) : R) hmμ)
    -- Expand any symmetric quadratic in the monomial basis.
    intro p hp
    let b := TauCeti.msymmBasis σ R 2
    have h := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, TauCeti.coe_msymmBasis, b] at h
    rw [← h]
    refine Submodule.sum_mem S fun ξ _ => S.smul_mem _ ?_
    have hξ := Finset.mem_univ ξ.val
    rw [Nat.Partition.univ_two, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with hξ | hξ <;> simp only [hξ, hmμ, hmν]

end EpsilonEridani
