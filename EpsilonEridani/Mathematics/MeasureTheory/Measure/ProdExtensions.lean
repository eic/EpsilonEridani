/-
Copyright (c) 2027 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure extensions

Swapping the coordinates of a joint measure transfers σ-finiteness from the original second
marginal to the swapped first marginal.
-/

public section

namespace EpsilonEridani

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- After swapping, the first marginal is σ-finite if the original second marginal is. -/
instance {β : Type*} [MeasurableSpace β] (ρ : Measure (α × β)) [SigmaFinite ρ.snd] :
    SigmaFinite (ρ.map Prod.swap).fst := by
  rw [Measure.fst_map_swap]
  infer_instance

end EpsilonEridani
