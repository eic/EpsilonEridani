/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Analysis.Asymptotics.Arith

/-!
# Big-O bounds for pairs

A pair is bounded in Big-O by a common comparison function exactly when both components are.
The comparison codomain needs only a `Norm` instance.
-/

public section

open Asymptotics

namespace EpsilonEridani

/-- A pair has a Big-O bound exactly when both components have that bound. This variant of
`Asymptotics.isBigO_prod_left` requires only `Norm` on the comparison codomain. -/
theorem isBigO_prod_left_iff {α E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Norm G] {l : Filter α} {f : α → E} {g : α → F}
    {k : α → G} : (fun a ↦ (f a, g a)) =O[l] k ↔ f =O[l] k ∧ g =O[l] k := by
  refine ⟨fun h ↦ ⟨isBigO_fst_prod.trans h, isBigO_snd_prod.trans h⟩, ?_⟩
  rintro ⟨hf, hg⟩
  have hsum : (fun a ↦ (f a, g a)) =O[l] fun a ↦ ‖f a‖ + ‖g a‖ := by
    refine IsBigO.of_norm_le fun a ↦ ?_
    rw [Prod.norm_mk]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hsum.trans (hf.norm_left.add hg.norm_left)

end EpsilonEridani
