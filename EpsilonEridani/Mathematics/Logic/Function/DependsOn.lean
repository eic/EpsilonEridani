/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Set.Image

/-!
# Dependence on variables under reindexing

This file extends `Mathlib.Logic.Function.DependsOn`. If a function `F` of
`x : Π k, α (σ k)` depends only on the variables in `S`, then the function
`f ↦ F (fun k => f (σ k))` of `f : Π i, α i`, obtained by reindexing along `σ : κ → ι`, depends
only on the variables in the image `σ '' S` (`DependsOn.comp_precomp`). For a non-dependent
`α` this is the function `f ↦ F (f ∘ σ)`.

The pointwise difference of functions depending on `s` and on `t` depends on `s ∪ t`
(`DependsOn.sub`), complementing the sums and scalar multiples of TauCeti's `DependsOn.add` and
`DependsOn.smul`.
-/

public section

open Set

variable {ι κ β : Type*} {α : ι → Type*}

/-- Reindexing the argument of a function along `σ : κ → ι` transports dependence on `S` to
dependence on the image `σ '' S`. -/
theorem DependsOn.comp_precomp {σ : κ → ι} {F : (Π k, α (σ k)) → β} {S : Set κ}
    (hF : DependsOn F S) : DependsOn (fun f : Π i, α i => F fun k => f (σ k)) (σ '' S) :=
  fun _ _ hff' => hF fun _ hk => hff' _ (mem_image_of_mem σ hk)

/-- The pointwise difference of a function depending on `s` and one depending on `t` depends on
`s ∪ t`. This is the subtractive companion of TauCeti's `DependsOn.add`. -/
theorem DependsOn.sub [Sub β] {f g : (Π i, α i) → β} {s t : Set ι} (hf : DependsOn f s)
    (hg : DependsOn g t) : DependsOn (f - g) (s ∪ t) :=
  fun _ _ h => congrArg₂ (· - ·) (hf fun i hi => h i (.inl hi)) (hg fun i hi => h i (.inr hi))
