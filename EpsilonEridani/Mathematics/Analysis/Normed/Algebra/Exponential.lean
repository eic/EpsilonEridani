/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
import EpsilonEridani.Mathematics.RingTheory.Idempotents

/-!
# The exponential of an element annihilated by a quadratic polynomial

Let `x` be an element of a complete normed algebra `𝔸` over `𝕂 = ℝ` or `ℂ` which is annihilated
by a monic quadratic polynomial that splits over `𝕂`. This file computes `exp (t • x)` in closed
form, in the two cases of distinct and of coinciding roots.

* If `(x - a) (x - b) = 0` with `a ≠ b`, the spectral projectors `P_a = (x - b) / (a - b)` and
  `P_b = (x - a) / (b - a)` are complementary orthogonal idempotents and `x = a P_a + b P_b`
  (`CompleteOrthogonalIdempotents.of_sub_mul_sub_eq_zero`). The exponential acts on each of them
  separately: `exp (t • x) = exp (t a) P_a + exp (t b) P_b`.
* If `(x - a)² = 0`, then `x = a + n` with `n = x - a` square-zero and commuting with `a`, so
  `exp (t • x) = exp (t a) (1 + t n)`.

For a matrix these are `Matrix.exp_smul_eq_of_sub_mul_sub_eq_zero` and
`Matrix.exp_smul_eq_of_sub_sq_eq_zero`. A `2 × 2` matrix over `ℂ` is always in one of the two cases,
according as its discriminant is non-zero or zero
(`Matrix.sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr`), and the two formulas are then the
closed form of the flow of a two-component linear system `u' = x u`.

## Main results

* `NormedSpace.exp_smul_eq_of_sub_mul_sub_eq_zero`: the spectral form for distinct roots.
* `NormedSpace.exp_smul_eq_of_sub_sq_eq_zero`: the Jordan form for a double root.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM (2008), §1.2, for the
  spectral (Sylvester) form of a function of a diagonalisable matrix.
-/

public section

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **The exponential of an element with two distinct eigenvalues.** If `(x - a) (x - b) = 0`
with `a ≠ b`, then `exp (t • x) = exp (t a) P_a + exp (t b) P_b`, with the complementary
idempotents `P_a = (a - b)⁻¹ (x - b)` and `P_b = (b - a)⁻¹ (x - a)`. -/
theorem exp_smul_eq_of_sub_mul_sub_eq_zero {x : 𝔸} {a b : 𝕂} (hab : a ≠ b)
    (h : (x - algebraMap 𝕂 𝔸 a) * (x - algebraMap 𝕂 𝔸 b) = 0) (t : 𝕂) :
    exp (t • x) = exp (t * a) • ((a - b)⁻¹ • (x - algebraMap 𝕂 𝔸 b)) +
      exp (t * b) • ((b - a)⁻¹ • (x - algebraMap 𝕂 𝔸 a)) := by
  have hC := CompleteOrthogonalIdempotents.of_sub_mul_sub_eq_zero hab h
  obtain ⟨hPQ0, hQP0, hPQ⟩ := CompleteOrthogonalIdempotents.pair_iff'ₛ.1 hC
  have hPP := hC.idem 0
  have hQQ := hC.idem 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hPP hQQ
  set P := (a - b)⁻¹ • (x - algebraMap 𝕂 𝔸 b)
  set Q := (b - a)⁻¹ • (x - algebraMap 𝕂 𝔸 a)
  -- the continuous ring homomorphism `𝕂 × 𝕂 → 𝔸`, `(u, v) ↦ u P_a + v P_b`
  let φ : 𝕂 × 𝕂 →+* 𝔸 :=
    { toFun := fun u => u.1 • P + u.2 • Q
      map_one' := by simpa using hPQ
      map_mul' := fun u v => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm, hPP.eq, hQQ.eq,
          hPQ0, hQP0, smul_zero, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  -- `φ` is a `let`-bound ring homomorphism; each `change` below only unfolds it to its underlying
  -- function `(u, v) ↦ u P_a + v P_b`
  have hφ : Continuous φ := by
    change Continuous fun u : 𝕂 × 𝕂 => u.1 • P + u.2 • Q
    fun_prop
  have hx : t • x = φ (t * a, t * b) := by
    change t • x = (t * a) • P + (t * b) • Q
    rw [mul_smul, mul_smul, ← smul_add, smul_add_smul_eq_self_of_ne hab]
  rw [hx, ← map_exp_of_mem_ball (𝕂 := 𝕂) φ hφ _
    ((expSeries_radius_eq_top 𝕂 (𝕂 × 𝕂)).symm ▸ edist_lt_top _ _)]
  change (exp (t * a, t * b)).1 • P + (exp (t * a, t * b)).2 • Q = _
  rw [Prod.fst_exp, Prod.snd_exp]

/-- **The exponential of an element with a double eigenvalue.** If `(x - a)² = 0`, then
`exp (t • x) = exp (t a) (1 + t (x - a))`: the exponential of a Jordan block. -/
theorem exp_smul_eq_of_sub_sq_eq_zero [CompleteSpace 𝔸] {x : 𝔸} {a : 𝕂}
    (h : (x - algebraMap 𝕂 𝔸 a) ^ 2 = 0) (t : 𝕂) :
    exp (t • x) = exp (t * a) • (1 + t • (x - algebraMap 𝕂 𝔸 a)) := by
  have hr {y : 𝔸} : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius :=
    (expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _
  set n := t • (x - algebraMap 𝕂 𝔸 a) with hn_def
  have hn : n ^ 2 = 0 := by rw [smul_pow, h, smul_zero]
  -- the exponential series of a square-zero element stops after its linear term
  have hexp : exp n = 1 + n := by
    rw [exp_eq_tsum 𝕂]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) fun i hi => by
      rw [pow_eq_zero_of_le (by simp at hi; omega) hn, smul_zero]]
    simp [Finset.sum_range_succ]
  have hx : t • x = algebraMap 𝕂 𝔸 (t * a) + n := by
    rw [hn_def, smul_sub, map_mul, Algebra.algebraMap_eq_smul_one t, smul_one_mul,
      add_sub_cancel]
  rw [hx, exp_add_of_commute_of_mem_ball (Algebra.commute_algebraMap_left _ _) hr hr,
    ← algebraMap_exp_comm, hexp, ← Algebra.smul_def]

end NormedSpace
