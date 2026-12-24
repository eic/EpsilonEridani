/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection

/-!
# Weighted Hilbert basis coefficient balls

For a Hilbert basis indexed by natural numbers, a bound on the squared coefficients weighted by
`(n+1)^(2s)` controls the norm of the tail after truncation. The tail estimate uses
Tau Ceti's `HilbertBasis.mul_norm_projection_sq_le`.
-/

public section

namespace EpsilonEridani

open scoped NNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The closed ball of radius `R` for the coefficient norm in `b` with weights `(n+1)^(2s)`.
Bounding all finite weighted squared sums also enforces summability of the weighted series. -/
def weightedCoeffClosedBall (s R : ℝ≥0) (b : HilbertBasis ℕ 𝕜 E) : Set E :=
  {f | ∀ t : Finset ℕ, ∑ n ∈ t, ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
    ‖b.repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2}

/-- Membership in the coefficient closed ball is the bound on finite weighted coefficient sums. -/
@[simp] theorem mem_weightedCoeffClosedBall {s R : ℝ≥0} {b : HilbertBasis ℕ 𝕜 E} {f : E} :
    f ∈ weightedCoeffClosedBall s R b ↔
      ∀ t : Finset ℕ, ∑ n ∈ t, ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
        ‖b.repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2 := Iff.rfl

/-- Membership in the coefficient closed ball is equivalent to summability of the weighted
squared coefficients with total sum at most `R²`. -/
theorem mem_weightedCoeffClosedBall_iff_summable_and_tsum_le
    {s R : ℝ≥0} {b : HilbertBasis ℕ 𝕜 E} {f : E} :
    f ∈ weightedCoeffClosedBall s R b ↔
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
        ‖b.repr f n‖ ^ 2) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
        ‖b.repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2 := by
  let a (n : ℕ) :=
    ((n : ℝ) + 1) ^ (2 * (s : ℝ)) * ‖b.repr f n‖ ^ 2
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  rw [mem_weightedCoeffClosedBall]
  constructor
  · intro h
    have hs := summable_of_sum_le ha h
    exact ⟨hs, hs.tsum_le_of_sum_le h⟩
  · rintro ⟨hs, h⟩ t
    exact (hs.sum_le_tsum t (fun n _ => ha n)).trans h

/-- For a vector in the weighted coefficient ball, the norm of the tail after the first `N`
basis vectors is at most `R/(N+1)^s`. -/
theorem norm_sub_projection_le_of_mem_weightedCoeffClosedBall (N : ℕ)
    {b : HilbertBasis ℕ 𝕜 E} {s R : ℝ≥0} {f : E} (hf : f ∈ weightedCoeffClosedBall s R b) :
    ‖f - b.projection (Finset.range N) f‖ ≤ (R : ℝ) / ((N : ℝ) + 1) ^ (s : ℝ) := by
  let w (n : ℕ) := ((n : ℝ) + 1) ^ (2 * (s : ℝ))
  have hw₀ (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (by positivity) _
  obtain ⟨hsum, hbound⟩ := mem_weightedCoeffClosedBall_iff_summable_and_tsum_le.mp hf
  have hw (n : ℕ) (hn : n ∈ (↑(Finset.range N) : Set ℕ)ᶜ) : w N ≤ w n := by
    have hNn : N ≤ n := by simpa using hn
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
      (by positivity)
  have htail : w N * ‖b.projection (↑(Finset.range N) : Set ℕ)ᶜ f‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    (b.mul_norm_projection_sq_le _ hw (fun n _ => hw₀ n)
      (by simpa only [← HilbertBasis.repr_apply_apply] using hsum.hasSum)).trans hbound
  have hweight : w N = (((N : ℝ) + 1) ^ (s : ℝ)) ^ (2 : ℕ) := by
    simp only [w, two_mul, Real.rpow_add (by positivity : 0 < (N : ℝ) + 1), pow_two]
  have hprojection : f - b.projection (Finset.range N) f =
      b.projection (↑(Finset.range N) : Set ℕ)ᶜ f := by
    rw [b.projection_compl]
    simp
  rw [hprojection]
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [hweight] at htail
  rw [mul_pow, mul_comm]
  exact htail

end EpsilonEridani
