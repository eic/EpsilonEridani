/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import EpsilonEridani.Mathematics.LinearAlgebra.UnitaryGroup

/-!
# Unitary scalars and one-by-one unitary matrices over `RCLike` fields

An element of an `RCLike` field is unitary iff it has norm one. Combined with
`Matrix.mem_unitary_iff_of_unique`, a one-by-one matrix over an `RCLike` field is unitary iff its
entry has norm one.

## Main results

* `RCLike.mem_unitary_iff_norm_eq_one`: an element of an `RCLike` field is unitary iff it has norm
  one.
* `Matrix.mem_unitary_iff_norm_eq_one_of_unique`: a one-by-one matrix over an `RCLike` field is
  unitary iff its entry has norm one.
-/

public section

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An element of an `RCLike` field is unitary iff it has norm one. -/
@[simp]
theorem mem_unitary_iff_norm_eq_one {x : 𝕜} : x ∈ unitary 𝕜 ↔ ‖x‖ = 1 := by
  rw [Unitary.mem_iff_star_mul_self, star_def, conj_mul,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  norm_cast

end RCLike

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- A matrix with a single row and column over an `RCLike` field is unitary iff its entry has norm
one. -/
theorem mem_unitary_iff_norm_eq_one_of_unique [RCLike 𝕜] [Unique n] (S : Matrix n n 𝕜) :
    S ∈ unitary (Matrix n n 𝕜) ↔ ‖S default default‖ = 1 :=
  (mem_unitary_iff_of_unique S).trans RCLike.mem_unitary_iff_norm_eq_one

end Matrix
