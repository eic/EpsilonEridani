/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Set.Image

/-!
# Dependence on variables under reindexing

This file extends `Mathlib.Logic.Function.DependsOn`. If a function `F` of
`x : Π k, α (σ k)` depends only on the variables in `S`, then the function
`f ↦ F (fun k => f (σ k))` of `f : Π i, α i`, obtained by reindexing along `σ : κ → ι`, depends
only on the variables in the image `σ '' S` (`DependsOn.comp_precomp`). For a non-dependent
`α` this is the function `f ↦ F (f ∘ σ)`.

Functions depending only on the variables in `S` are closed under the pointwise algebraic
operations on their values: `DependsOn.add`, `DependsOn.neg`, `DependsOn.sub`,
`DependsOn.const_smul` and `DependsOn.finset_sum`.
-/

public section

open Set

variable {ι κ β : Type*} {α : ι → Type*}

/-- Reindexing the argument of a function along `σ : κ → ι` transports dependence on `S` to
dependence on the image `σ '' S`. -/
theorem DependsOn.comp_precomp {σ : κ → ι} {F : (Π k, α (σ k)) → β} {S : Set κ}
    (hF : DependsOn F S) : DependsOn (fun f : Π i, α i => F fun k => f (σ k)) (σ '' S) :=
  fun _ _ hff' => hF fun _ hk => hff' _ (mem_image_of_mem σ hk)

section Algebra

variable {f g : (Π i, α i) → β} {S : Set ι}

/-- The sum of two functions depending only on the variables in `S` depends only on them. -/
theorem DependsOn.add [Add β] (hf : DependsOn f S) (hg : DependsOn g S) : DependsOn (f + g) S :=
  fun _ _ h => congrArg₂ (· + ·) (hf h) (hg h)

/-- The negation of a function depending only on the variables in `S` depends only on them. -/
theorem DependsOn.neg [Neg β] (hf : DependsOn f S) : DependsOn (-f) S :=
  fun _ _ h => congrArg Neg.neg (hf h)

/-- The difference of two functions depending only on the variables in `S` depends only on
them. -/
theorem DependsOn.sub [Sub β] (hf : DependsOn f S) (hg : DependsOn g S) : DependsOn (f - g) S :=
  fun _ _ h => congrArg₂ (· - ·) (hf h) (hg h)

/-- A constant multiple of a function depending only on the variables in `S` depends only on
them. -/
theorem DependsOn.const_smul {M : Type*} [SMul M β] (c : M) (hf : DependsOn f S) :
    DependsOn (c • f) S :=
  fun _ _ h => congrArg (c • ·) (hf h)

/-- A finite sum of functions depending only on the variables in `S` depends only on them. -/
theorem DependsOn.finset_sum {τ : Type*} [AddCommMonoid β] {F : τ → (Π i, α i) → β}
    (u : Finset τ) (hF : ∀ t ∈ u, DependsOn (F t) S) : DependsOn (∑ t ∈ u, F t) S :=
  fun _ _ h => by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun t ht => hF t ht h

end Algebra
