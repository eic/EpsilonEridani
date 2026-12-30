/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.Eigenbasis

/-!
# Norm bounds in a basis of generator eigenvectors

TauCeti's coordinate formula bounds the norm of an orbit using an upper bound on the
eigenvalues at the nonzero coordinates of the initial vector.
-/

public section

open TauCeti.Semigroups
open scoped NNReal

namespace EpsilonEridani

/-- If the generator eigenvalues at the nonzero coordinates of `f` are at most `ω`, the orbit
at time `t` has norm at most `exp (ω * t) * ‖f‖`. -/
theorem norm_apply_le_of_generator_eq_smul
    {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S : StronglyContinuousSemigroup X} {b : HilbertBasis ι ℝ X} {μ : ι → ℝ}
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = μ i • b i)
    {f : X} {ω : ℝ} (h : ∀ i, b.repr f i ≠ 0 → μ i ≤ ω) (t : ℝ≥0) :
    ‖S t f‖ ≤ Real.exp (ω * t) * ‖f‖ := by
  rw [← b.repr.norm_map (S t f), ← b.repr.norm_map f,
    ← Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  rw [StronglyContinuousSemigroup.repr_apply_of_generator_eq_smul hb, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  by_cases hi : b.repr f i = 0
  · simp [hi]
  · simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (h i hi) t.coe_nonneg)) (norm_nonneg _)

end EpsilonEridani
