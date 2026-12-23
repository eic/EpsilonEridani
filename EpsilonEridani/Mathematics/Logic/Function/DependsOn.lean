/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Set.Image

/-!
# Dependence on variables under reindexing

This file extends `Mathlib.Logic.Function.DependsOn`. If a function `F` of `x : κ → α` depends
only on the variables in `S`, then the function `f ↦ F (f ∘ σ)` of `f : ι → α`, obtained by
reindexing along `σ : κ → ι`, depends only on the variables in the image `σ '' S`
(`DependsOn.comp_precomp`).
-/

public section

open Set

variable {ι κ α β : Type*}

/-- Reindexing the argument of a function along `σ : κ → ι` transports dependence on `S` to
dependence on the image `σ '' S`. -/
theorem DependsOn.comp_precomp {σ : κ → ι} {F : (κ → α) → β} {S : Set κ} (hF : DependsOn F S) :
    DependsOn (fun f : ι → α => F (f ∘ σ)) (σ '' S) :=
  fun _ _ hff' => hF fun _ hk => hff' _ (mem_image_of_mem σ hk)
