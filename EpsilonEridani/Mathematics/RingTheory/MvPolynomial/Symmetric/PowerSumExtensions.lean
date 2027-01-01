/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
public import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.HarmonicExtensions
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Power sums of symmetric polynomials

The power sums give a two-element spanning set for the symmetric homogeneous quadratics.
The Laplacian on power sums lowers the degree by two.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [Fintype σ]

/-- Over a rational algebra, the symmetric homogeneous quadratics are spanned by the second
power sum and the square of the first power sum. -/
theorem span_psum_two_eq_symmetricHomogeneousSubmodule [CommRing R] [Algebra ℚ R] :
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
  · rw [← TauCeti.span_psumPart_eq_symmetricHomogeneousSubmodule]
    apply Submodule.span_le.mpr
    rintro _ ⟨μ, rfl⟩
    apply Submodule.subset_span
    rcases Nat.Partition.sort_parts_two μ with h | h <;>
      have hparts := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h <;>
      rw [Multiset.sort_eq] at hparts <;>
      simp [psumPart, hparts, pow_two]

/-- The Laplacian of the `k`-th power sum is `k (k - 1)` times the `(k - 2)`-nd power sum. -/
theorem laplacian_psum [CommSemiring R] (k : ℕ) :
    laplacian (psum σ R k) = (k * (k - 1)) • psum σ R (k - 2) :=
  laplacian_sum_X_pow k

end EpsilonEridani
