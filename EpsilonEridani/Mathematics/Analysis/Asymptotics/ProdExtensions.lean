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

A pair is bounded in Big-O by a common comparison function whenever both components are.
The comparison codomain needs only a `Norm` instance.
-/

public section

open Asymptotics

namespace EpsilonEridani.Asymptotics

/-- Combine componentwise Big-O bounds into a Big-O bound on their pair.
This variant of `Asymptotics.IsBigO.prod_left` requires only `Norm` on the comparison codomain.
With `open EpsilonEridani`, use `hf.prod_left' hg`. -/
theorem IsBigO.prod_left' {α E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Norm G] {l : Filter α} {f : α → E} {g : α → F}
    {k : α → G} (hf : f =O[l] k) (hg : g =O[l] k) : (fun a ↦ (f a, g a)) =O[l] k := by
  have hsum : (fun a ↦ (f a, g a)) =O[l] fun a ↦ ‖f a‖ + ‖g a‖ := by
    refine IsBigO.of_norm_le fun a ↦ ?_
    rw [Prod.norm_mk]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hsum.trans (hf.norm_left.add hg.norm_left)

end EpsilonEridani.Asymptotics
