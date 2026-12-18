/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# The trace of a unitary matrix

The trace of a unitary `n × n` matrix has norm at most `n`. The bound is attained by the
identity.

This is the bound behind the statement that a normalised trace `(1 / n) Re Tr U` of a unitary
matrix lies in `[-1, 1]`, which is how the dipole and the higher Wilson-line correlators of a
configuration are bounded.

The real part of the trace of `U Vᴴ` also measures how far apart two unitary matrices are: a
unitary matrix has squared Frobenius norm `n`, so their squared Frobenius distance is
`‖U - V‖² = 2 (n - Re Tr(U Vᴴ))`.

## Main results

- `Matrix.norm_trace_le_card_of_mem_unitaryGroup`: `‖Tr U‖ ≤ n` for unitary `U`.
- `Matrix.abs_inv_card_mul_re_trace_le_one_of_mem_unitaryGroup`: `|(1 / n) Re Tr U| ≤ 1` for
  unitary `U`.
- `Matrix.frobenius_norm_sq_of_mem_unitaryGroup`: `‖U‖² = n` in the Frobenius norm, for unitary
  `U`.
- `Matrix.frobenius_norm_sub_sq_of_mem_unitaryGroup`: `‖U - V‖² = 2 (n - Re Tr(U Vᴴ))` in the
  Frobenius norm, for unitary `U` and `V`.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The trace of a unitary matrix has norm at most the dimension. -/
theorem norm_trace_le_card_of_mem_unitaryGroup {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) : ‖U.trace‖ ≤ Fintype.card n :=
  calc ‖U.trace‖ ≤ ∑ i, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i
    _ = Fintype.card n := by simp

/-- The real part of the normalised trace `(1 / n) Tr U` of a unitary `n × n` matrix lies in
`[-1, 1]`. For `n = 0` the normalised trace is `0`. -/
theorem abs_inv_card_mul_re_trace_le_one_of_mem_unitaryGroup {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) :
    |(Fintype.card n : ℝ)⁻¹ * RCLike.re U.trace| ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · simp
  · rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos),
      mul_one]
    exact (RCLike.abs_re_le_norm _).trans (norm_trace_le_card_of_mem_unitaryGroup hU)

open scoped Matrix.Norms.Frobenius in
/-- A unitary `n × n` matrix has squared Frobenius norm `‖U‖² = n`. -/
theorem frobenius_norm_sq_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    ‖U‖ ^ 2 = Fintype.card n := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [@norm_sq_eq_re_inner 𝕜, frobenius_inner_eq_trace_conjTranspose_mul, h]
  simp

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius distance between two unitary `n × n` matrices is
`‖U - V‖² = 2 (n - Re Tr(U Vᴴ))`. -/
theorem frobenius_norm_sub_sq_of_mem_unitaryGroup {U V : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup n 𝕜) :
    ‖U - V‖ ^ 2 = 2 * (Fintype.card n - RCLike.re (U * Vᴴ).trace) := by
  have hinner : RCLike.re (inner 𝕜 U V) = RCLike.re (U * Vᴴ).trace := by
    rw [inner_re_symm, frobenius_inner_eq_trace_conjTranspose_mul, trace_mul_comm]
  rw [@norm_sub_sq 𝕜, frobenius_norm_sq_of_mem_unitaryGroup hU,
    frobenius_norm_sq_of_mem_unitaryGroup hV, hinner]
  ring

end Matrix
