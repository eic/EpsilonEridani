/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Power sums of symmetric polynomials

When two is a unit, the second power sum and the square of the first power sum span the symmetric
homogeneous quadratics. This reduces calculations on these quadratics to power sums, for which
variable expansion and the Laplacian have explicit formulas.

The spanning result uses TauCeti’s monomial basis and its expansion of power sums in that basis.
The Laplacian formula uses TauCeti’s `MvPolynomial.laplacian_X_pow_mul`.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [Fintype σ]

/-- Substituting `X i ^ p` for each variable multiplies the index of a power sum by `p`. -/
@[simp↓] theorem expand_psum [CommSemiring R] (p k : ℕ) :
    expand p (psum σ R k) = psum σ R (p * k) := by
  simp only [psum, map_sum, map_pow, expand_X, pow_mul]

/-- The second power sum is the sum-of-squares polynomial `∑ i, X i ^ 2` denoted by `normSq`. -/
theorem psum_two_eq_normSq [CommSemiring R] : psum σ R 2 = normSq σ R := by
  rw [psum, normSq_def]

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
    let μ := Nat.Partition.indiscrete 2
    let ν := TauCeti.Nat.Partition.ones 2
    have hμ : μ.parts = {2} := Nat.Partition.indiscrete_parts (by decide)
    have hν : ν.parts = (([1, 1] : List ℕ) : Multiset ℕ) := by
      rw [TauCeti.Nat.Partition.ones_parts]
      rfl
    have hne : μ ≠ ν := by
      intro h
      have hcard := congrArg (fun ξ : Nat.Partition 2 => ξ.parts.card) h
      simp [hμ, hν] at hcard
    have hcases (ξ : Nat.Partition 2) : ξ = μ ∨ ξ = ν := by
      rcases Nat.Partition.sort_parts_two ξ with h | h
      · left
        apply Nat.Partition.ext
        simpa [hμ] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
      · right
        apply Nat.Partition.ext
        simpa [hν] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {μ, ν} := by
      ext ξ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcases ξ
    have hcross : μ.mergeCount ν = 0 := by
      by_contra h
      exact hne (Nat.Partition.dominates_indiscrete_iff.mp
        (Nat.Partition.dominates_of_mergeCount_ne_zero h)).symm
    have hpsum₂ : psum σ R 2 = msymm σ R μ := by
      simpa [psumPart_indiscrete _ _ (by decide : 2 ≠ 0), hμ, huniv, Finset.sum_pair hne,
        hcross, Nat.Partition.mergeCount_self, μ]
        using TauCeti.psumPart_eq_sum_mergeCount_smul_msymm (σ := σ) R μ
    have hpsum₁ : psum σ R 1 ^ 2 = (ν.mergeCount μ : R) • msymm σ R μ +
        (2 : R) • msymm σ R ν := by
      simpa [psumPart, hν, huniv, Finset.sum_pair hne, Nat.Partition.mergeCount_self, pow_two]
        using TauCeti.psumPart_eq_sum_mergeCount_smul_msymm (σ := σ) R ν
    let S := Submodule.span R {psum σ R 2, psum σ R 1 ^ 2}
    have hmμ : msymm σ R μ ∈ S := by
      rw [← hpsum₂]
      exact Submodule.subset_span (by simp)
    have hmν : msymm σ R ν ∈ S := by
      have hpow : psum σ R 1 ^ 2 ∈ S := Submodule.subset_span (by simp)
      rw [hpsum₁] at hpow
      apply (S.smul_mem_iff_of_isUnit h2).mp
      simpa only [add_sub_cancel_left] using
        S.sub_mem hpow (S.smul_mem (ν.mergeCount μ : R) hmμ)
    intro p hp
    let b := TauCeti.msymmBasis σ R 2
    have h := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, TauCeti.coe_msymmBasis, b] at h
    rw [← h]
    exact Submodule.sum_mem S fun ξ _ =>
      S.smul_mem _ ((hcases ξ.val).elim (fun h => h.symm ▸ hmμ) (fun h => h.symm ▸ hmν))

/-- The Laplacian of the `k`-th power sum is `k (k - 1)` times the `(k - 2)`-nd power sum,
with zero coefficient for `k < 2`. -/
@[simp↓] theorem laplacian_psum [CommSemiring R] (k : ℕ) :
    laplacian (psum σ R k) = (k * (k - 1)) • psum σ R (k - 2) := by
  simp only [psum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using laplacian_X_pow_mul i (h := (1 : MvPolynomial σ R))
    (by simpa using laplacian_C (1 : R)) (by simp) k

end EpsilonEridani
