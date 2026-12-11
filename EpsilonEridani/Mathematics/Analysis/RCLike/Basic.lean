/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Unitary scalars over `RCLike` fields

An element of an `RCLike` field is unitary iff it has norm one. Together with
`Matrix.mem_unitary_iff_of_unique`, this reduces unitarity of a one-by-one matrix over an `RCLike`
field to its entry having norm one.

## Main results

* `RCLike.mem_unitary_iff_norm_eq_one`: an element of an `RCLike` field is unitary iff it has norm
  one.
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
